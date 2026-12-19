import FloatSlotLaw
import FloatX86Primitive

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

def direct (src entry : String) (contracts : List String) (web : Data) (target : Target) : Option Nat :=
  match basic src entry contracts web target with
  | some n => some n
  | none =>
    match target with
    | .wasm => Slots.verify src entry contracts web (fun _ _ => true)
    | _ => none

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
  split at ok
  · obtain ⟨book,id,f,op,parsed,root,name,_,length,positive,certified⟩ :=
      (Slots.verify_sound ok).1
    refine ⟨book,id,f,parsed,root,name,length,positive,?_⟩
    intro x y
    obtain ⟨result,wasm,laws⟩ := certified x y
    exact ⟨Machine.Primitive.eval op x y,result,laws,wasm,wasm⟩
  contradiction

#print axioms direct_sound
end Sator.FloatSource.ExactLaw
