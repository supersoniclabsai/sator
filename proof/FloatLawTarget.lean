import FloatSlotImages
import FloatSlotPtx

/-! Direct application review. Certify the contract against the supplied
    Wasm, then use that same Wasm as the equality witness for each target. -/
namespace Sator.FloatSource.ExactLaw
open Binary64 WasmBytes

inductive Target where
  | wasm
  | elf (image : Data)
  | ptx (image : Data)
  | verilog (library image : Data)

def accepts (src name : String) (web : Data) : Target → Bool
  | .wasm => true
  | .elf image => X64.Primitive.check [src] name web image
  | .ptx image => Gpu.Primitive.check [src] name web image
  | .verilog library image => Circuit.Primitive.check library [src] name web image

def executes (name : String) (web : Data) (x y result : Bits) : Target → Prop
  | .wasm => Machine.runModule web name [x.toNat,y.toNat] = some (.double result)
  | .elf image => X64.run image [x.toNat,y.toNat] = some result
  | .ptx image => ∃ gpu, Gpu.schedule name web = some gpu ∧ Gpu.file name gpu = some image ∧
      Gpu.run gpu [x.toNat,y.toNat] = some result ∧
      ∀ n lane data old, lane < n → data lane = x → data (n+lane) = y →
        Gpu.laneResult name web image n data old lane = some result
  | .verilog library image => ∃ p, Circuit.build name web = some p ∧
      Circuit.wrapper name p ++ library = image ∧ Circuit.run p [x.toNat,y.toNat] = some result

theorem executes_of_wasm {src name : String} {web : Data} {x y result : Bits} {target : Target}
    (accepted : accepts src name web target)
    (ran : Machine.runModule web name [x.toNat,y.toNat] = some (.double result)) :
    executes name web x y result target := by
  cases target with
  | wasm => exact ran
  | elf image =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := X64.Primitive.sound (sources := [src]) accepted
    obtain ⟨_,wasm,_,cpu⟩ := all x y
    exact cpu.trans (congrArg some (Machine.Value.double.inj (Option.some.inj (wasm.symm.trans ran))))
  | ptx image =>
    obtain ⟨_,_,_,_,p,_,_,_,_,_,_,plan,text,all,batch⟩ := Gpu.Primitive.sound (sources := [src]) accepted
    obtain ⟨_,wasm,gpu⟩ := all x y
    have same := Machine.Value.double.inj (Option.some.inj (wasm.symm.trans ran))
    refine ⟨p,plan,text,gpu.trans (congrArg some same),?_⟩
    intro n i data old active a b
    rw [batch]
    simp only [active,ite_true,a,b,same]
  | verilog library image =>
    obtain ⟨_,_,_,_,p,_,_,_,_,_,_,plan,wrapper,all⟩ := Circuit.Primitive.sound (sources := [src]) accepted
    obtain ⟨_,wasm,board⟩ := all x y
    exact ⟨p,plan,wrapper,board.trans (congrArg some (Machine.Value.double.inj (Option.some.inj
      (wasm.symm.trans ran))))⟩

def basic (src entry : String) (contracts : List String) (web : Data) (target : Target) : Option Nat := do
  let count ← certify src entry contracts web
  guard (accepts src entry web target)
  return count

theorem basic_sound {src entry : String} {contracts : List String} {web : Data}
    {target : Target} {count : Nat}
    (ok : basic src entry contracts web target = some count) :
    ∃ book id f, read [src] contracts = .ok book ∧ book.defs[(id : Nat)]? = some f ∧
      f.decl.name = entry ∧ book.laws.length = count ∧ count > 0 ∧
      ∀ x y : Bits, ∃ z : Bits,
        let args := [x.toNat,y.toNat]
        applyMethod book.defs f args = .ok z.toNat ∧
        (∀ clause ∈ book.laws, holds book f args clause ∧ applyMethod book.defs clause args = .ok 1) ∧
        Machine.runModule web entry args = some (.double (observe z)) ∧
        executes entry web x y (observe z) target := by
  unfold basic at ok
  cases spec : certify src entry contracts web with
  | none => simp [spec] at ok
  | some n =>
    simp only [spec,Option.bind_eq_bind,Option.bind_some,guard,Option.pure_def] at ok
    split at ok
    all_goals try contradiction
    rename_i accepted
    cases ok
    obtain ⟨book,id,f,op,parsed,root,name,_,length,positive,checks⟩ := certify_sound spec
    refine ⟨book,id,f,parsed,root,name,length,positive,?_⟩
    intro x y
    obtain ⟨run,wasm,laws⟩ := checks x y
    exact ⟨Machine.Primitive.eval op x y,run,laws,wasm,executes_of_wasm accepted wasm⟩

def localAccept (name : String) (web : Data) (target : Target) (n : Nat) (ops : List Slots.Cmd) : Bool :=
  match target with
  | .wasm => true
  | .elf image =>
    match Circuit.build name web with
    | none => false
    | some p => Native.file p == some image && Circuit.Local.accepts p n ops &&
        X64.Local.accepts image n ops
  | .ptx image =>
    match Gpu.schedule name web with
    | none => false
    | some p => Gpu.file name p == some image && Gpu.Local.accepts p n ops
  | .verilog library image =>
    match Circuit.build name web with
    | none => false
    | some p => Circuit.wrapper name p ++ library == image && Circuit.Local.accepts p n ops

theorem local_exec {name : String} {web : Data} {target : Target}
    {n : Nat} {ops : List Slots.Cmd} {e : Machine.Formula.Expr}
    (ok : localAccept name web target n ops) (bound : n ≤ 95) (size : ops.length ≤ 512)
    (ran : Slots.run ops (Slots.start n) = some e) (x y : Bits)
    (wasm : Machine.runModule web name [x.toNat,y.toNat] =
      some (.double (observe (Machine.Formula.value x y e)))) :
    executes name web x y (observe (Machine.Formula.value x y e)) target := by
  cases target with
  | wasm => exact wasm
  | elf image =>
    rw [localAccept] at ok
    split at ok <;> try contradiction
    exact X64.Local.run_ok (Bool.and_eq_true_iff.mp ok).2 bound size ran x y
  | ptx image =>
    rw [localAccept] at ok
    split at ok <;> try contradiction
    rename_i gpu plan
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    refine ⟨gpu,plan,ok.1,Gpu.Local.run_ok ok.2 size ran x y,?_⟩
    intro count i data old active a b
    rw [Gpu.Local.lane plan ok.1 ok.2 size ran count i data old active,a,b]
  | verilog library image =>
    rw [localAccept] at ok
    split at ok <;> try contradiction
    rename_i p plan
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨p,plan,ok.1,Circuit.Local.run_ok ok.2 bound size ran x y⟩

def direct (src entry : String) (contracts : List String) (web : Data) (target : Target) : Option Nat :=
  match basic src entry contracts web target with
  | some n => some n
  | none => Slots.verify src entry contracts web (localAccept entry web target)

theorem direct_sound {src entry : String} {contracts : List String} {web : Data}
    {target : Target} {count : Nat}
    (ok : direct src entry contracts web target = some count) :
    ∃ book id f, read [src] contracts = .ok book ∧ book.defs[(id : Nat)]? = some f ∧
      f.decl.name = entry ∧ book.laws.length = count ∧ count > 0 ∧
      ∀ x y : Bits, ∃ z : Bits,
        let args := [x.toNat,y.toNat]
        applyMethod book.defs f args = .ok z.toNat ∧
        (∀ clause ∈ book.laws, holds book f args clause ∧ applyMethod book.defs clause args = .ok 1) ∧
        Machine.runModule web entry args = some (.double (observe z)) ∧
        executes entry web x y (observe z) target := by
  unfold direct at ok
  split at ok
  · rename_i n accepted
    cases ok
    exact basic_sound accepted
  obtain ⟨book,id,f,e,parsed,root,name,_,_,checked,length,positive,certified⟩ := Slots.verify_sound ok
  obtain ⟨_,_,_,_,_,bound,size,ran,accepted⟩ := Slots.layout checked
  refine ⟨book,id,f,parsed,root,name,length,positive,?_⟩
  intro x y
  obtain ⟨result,wasm,laws⟩ := certified x y
  exact ⟨Machine.Formula.value x y e,result,laws,wasm,local_exec accepted bound size ran x y wasm⟩

#print axioms direct_sound
end Sator.FloatSource.ExactLaw
