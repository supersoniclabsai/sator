import OperaLaws64
import FloatLawTarget

/-! The optional reference only sees the checked arithmetic tree. It
    cannot supply input to OPERA or replace any compiler output. -/
namespace Sator.OperaPipeline.Portable
open FloatSource Binary64 WasmBytes KernelSource.Web.Machine.Compilation

def slotReference (entry : String) (ref : Option String) (n : Nat) (ops : List Slots.Cmd) : Bool :=
  match ref with
  | none => true
  | some text =>
    match read [text] [],Slots.run ops (Slots.start n) with
    | .ok spec,some e =>
      match spec.defs with
      | [f] => f.decl.name == entry && decide (Bindings.normalize f = some e)
      | _ => false
    | _,_ => false

theorem slotReference_sound {entry : String} {ref : Option String} {n : Nat}
    {ops : List Slots.Cmd} {e : Machine.Formula.Expr}
    (ok : slotReference entry ref n ops) (ran : Slots.run ops (Slots.start n) = some e)
    (text : String) (h : ref = some text) :
    ∃ spec g, read [text] [] = .ok spec ∧ spec.defs = [g] ∧ g.decl.name = entry ∧
      ∀ x y : Bits, applyMethod spec.defs g [x.toNat,y.toNat] =
        .ok (Machine.Formula.value x y e).toNat := by
  subst ref
  cases parsed : read [text] [] with
  | error err => simp [slotReference,parsed] at ok
  | ok spec =>
    simp only [slotReference,parsed,ran] at ok
    split at ok <;> try contradiction
    rename_i g single
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    exact ⟨spec,g,rfl,single,ok.1,Bindings.source ok.2 spec.defs⟩

def slotTargets (entry : String) (ref : Option String) (web elf ptx verilog library : Data)
    (n : Nat) (ops : List Slots.Cmd) : Bool :=
  slotReference entry ref n ops &&
  ExactLaw.localAccept entry web (.elf elf) n ops &&
  ExactLaw.localAccept entry web (.ptx ptx) n ops &&
  ExactLaw.localAccept entry web (.verilog library verilog) n ops

def slotTrace (compiler : String) (seed : Data) (src entry : String)
    (web elf ptx verilog library : Data) : Bool :=
  let rom := verilog.take (verilog.length - library.length)
  rom ++ library == verilog &&
  traceOK (Trace.inspect compiler seed src ("binary64:" ++ entry) web
    [("lower64",KernelSource.Web.Machine.request src entry,web)]) &&
  traceOK (fpDevice .elf compiler seed src entry web elf) &&
  traceOK (fpDevice .ptx compiler seed src entry web ptx) &&
  traceOK (fpDevice .rtl compiler seed src entry web rom)

theorem slotTrace_sound {compiler src entry : String} {seed web elf ptx verilog library : Data}
    (ok : slotTrace compiler seed src entry web elf ptx verilog library) :
    ∃ rom, rom ++ library = verilog ∧
      Generates compiler seed src ("binary64:" ++ entry) web ∧
      Trace.Observed compiler seed src ("binary64:" ++ entry) web
        [("lower64",KernelSource.Web.Machine.request src entry,web)] ∧
      Written .elf compiler seed src entry web elf ∧
      Written .ptx compiler seed src entry web ptx ∧
      Written .rtl compiler seed src entry web rom := by
  simp only [slotTrace,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨file,lower⟩,host⟩,device⟩,board⟩ := ok
  obtain ⟨app,h,seen,x⟩ := fp_device (traceOK_ok lower) (traceOK_ok host)
  obtain ⟨_,d,_,y⟩ := fp_device (traceOK_ok lower) (traceOK_ok device)
  obtain ⟨_,b,_,z⟩ := fp_device (traceOK_ok lower) (traceOK_ok board)
  exact ⟨_,file,app,seen,⟨h,x⟩,⟨d,y⟩,⟨b,z⟩⟩

def reviewSlots (compiler : String) (seed : Data) (src entry : String) (contracts : List String)
    (ref : Option String) (web elf ptx verilog library : Data) : Option Nat := do
  let count ← Slots.verify src entry contracts web (slotTargets entry ref web elf ptx verilog library)
  guard (slotTrace compiler seed src entry web elf ptx verilog library)
  return count

theorem reviewSlots_sound {compiler src entry : String} {contracts : List String}
    {ref : Option String} {seed web elf ptx verilog library : Data} {count : Nat}
    (ok : reviewSlots compiler seed src entry contracts ref web elf ptx verilog library = some count) :
    slotTrace compiler seed src entry web elf ptx verilog library ∧
    ∃ book id f e, read [src] contracts = .ok book ∧ book.defs[(id : Nat)]? = some f ∧
      f.decl.name = entry ∧ Web.image book entry id = some web ∧
      book.laws.length = count ∧ count > 0 ∧
      (∀ text, ref = some text → ∃ spec g, read [text] [] = .ok spec ∧ spec.defs = [g] ∧
        g.decl.name = entry ∧ ∀ x y : Bits, applyMethod spec.defs g [x.toNat,y.toNat] =
          .ok (Machine.Formula.value x y e).toNat) ∧
      ∀ x y : Bits,
        let args := [x.toNat,y.toNat]
        let z := Machine.Formula.value x y e
        applyMethod book.defs f args = .ok z.toNat ∧
        (∀ clause ∈ book.laws, holds book f args clause ∧ applyMethod book.defs clause args = .ok 1) ∧
        Machine.runModule web entry args = some (.double (observe z)) ∧
        ExactLaw.executes entry web x y (observe z) (.elf elf) ∧
        ExactLaw.executes entry web x y (observe z) (.ptx ptx) ∧
        ExactLaw.executes entry web x y (observe z) (.verilog library verilog) := by
  simp only [reviewSlots,Option.bind_eq_bind,Option.bind_eq_some_iff,guard,Option.pure_def] at ok
  obtain ⟨_,pass,_,trace,eq⟩ := ok
  split at trace <;> try contradiction
  rename_i traced
  cases eq
  obtain ⟨book,id,f,e,parsed,root,name,image,_,checked,length,positive,cert⟩ :=
    Slots.verify_sound pass
  obtain ⟨_,_,_,_,_,bound,size,ran,accepted⟩ := Slots.layout checked
  simp only [slotTargets,Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨reference,cpu⟩,gpu⟩,board⟩ := accepted
  refine ⟨traced,book,id,f,e,parsed,root,name,image,length,positive,slotReference_sound reference ran,?_⟩
  intro x y
  obtain ⟨result,wasm,laws⟩ := cert x y
  exact ⟨result,laws,wasm,ExactLaw.local_exec cpu bound size ran x y wasm,
    ExactLaw.local_exec gpu bound size ran x y wasm,ExactLaw.local_exec board bound size ran x y wasm⟩

#print axioms slotTrace_sound
#print axioms reviewSlots_sound
end Sator.OperaPipeline.Portable
