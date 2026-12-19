import FloatSlotWasm

namespace Sator.FloatSource.Slots
open Machine.Primitive Machine.Formula ExactLaw Bindings Binary64

def expected : List Function → List Op
  | [] => []
  | f::_ =>
    match f.decl.args,f.body with
    | [(a,64),(b,64)],.bind _ t _ => arithmeticCandidates a b t
    | _,_ => []

def verify (src name : String) (contracts : List String) (web : WasmBytes.Data)
    (accept : Nat → List Cmd → Bool) : Option Nat := do
  let .ok book := read [src] contracts | none
  let id := book.defs.findIdx (·.decl.name == name)
  let f ← book.defs[id]?
  guard (f.decl.name == name && decide (book.laws.length > 0) && contracts.all hasLaw)
  let e ← normalize f
  guard ((expected book.laws).any (fun op => agrees e op && book.laws.all (ExactLaw.gate id op)))
  guard (Web.image book name id == some web && check name web accept e)
  return book.laws.length

theorem verify_sound {src name : String} {contracts : List String} {web : WasmBytes.Data}
    {accept : Nat → List Cmd → Bool} {total : Nat}
    (ok : verify src name contracts web accept = some total) :
    ∃ book id f e, read [src] contracts = .ok book ∧ book.defs[(id : Nat)]? = some f ∧
      f.decl.name = name ∧ Web.image book name id = some web ∧
      normalize f = some e ∧ check name web accept e ∧
      book.laws.length = total ∧ total > 0 ∧
      ∀ x y : Bits,
        let args := [x.toNat,y.toNat]
        let z := value x y e
        applyMethod book.defs f args = .ok z.toNat ∧
        Machine.runModule web name args = some (.double (observe z)) ∧
        ∀ clause ∈ book.laws, holds book f args clause ∧ applyMethod book.defs clause args = .ok 1 := by
  unfold verify at ok
  split at ok
  all_goals try contradiction
  rename_i book parsed
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,guard] at ok
  obtain ⟨f,root,_,entry,e,norm,_,laws,_,artifacts,eq⟩ := ok
  split at entry <;> try contradiction
  split at laws <;> try contradiction
  split at artifacts <;> try contradiction
  rename_i valid matchesLaw checked
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.any_eq_true] at valid matchesLaw checked
  obtain ⟨op,_,same,allLaws⟩ := matchesLaw
  obtain ⟨ret,a,b,_,params,_⟩ := normalized norm
  cases eq
  refine ⟨book,_,f,e,parsed,root,valid.1.1,checked.1,norm,checked.2,rfl,valid.1.2,?_⟩
  intro x y
  refine ⟨source norm book.defs x y,file_run checked.2 x y,?_⟩
  intro clause member
  have clauseOk := List.all_eq_true.mp allLaws clause member
  have result := gate_sound root (realizes norm same) (by decide) clauseOk x y
  refine ⟨?_,result⟩
  unfold ExactLaw.gate at clauseOk
  split at clauseOk
  · rename_i lawParams _
    simp [holds,params,lawParams,result]; rfl
  contradiction

#print axioms verify_sound
end Sator.FloatSource.Slots
