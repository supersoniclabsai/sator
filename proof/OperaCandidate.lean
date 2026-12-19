import KernelCompiler

/-! The proposed files are private until the independent review accepts.
    Check the compiler image against its reviewed source before interpreting
    the supplied instructions. No external Wasm runtime executes this seed. -/
namespace Sator.OperaPipeline.Portable
open KernelSource KernelSource.Web KernelSource.Web.Machine WasmBytes

def candidate (compiler : String) (seed : Data) (src name : String)
    (suffix : Data) : Option (List UInt8) :=
  match Web.check compiler "compile" seed with
  | .error _ => none
  | .ok _ =>
    match Compilation.produce compiler seed src name with
    | none => none
    | some bytes =>
      let file := bytes ++ suffix
      if !bytes.isEmpty && file.length ≤ 1048576 && file.all (· < 256)
      then some (file.map UInt8.ofNat)
      else none

theorem candidate_sound {compiler src name : String} {seed suffix : Data} {file : List UInt8}
    (ok : candidate compiler seed src name suffix = some file) :
    (∃ book methods id, KernelSource.read compiler = .ok book ∧
      book.findIdx? (·.name == "compile") = some id ∧
      Linked book book methods ∧ image methods "compile" id = seed) ∧
    ∃ raw, Compilation.produce compiler seed src name = some raw ∧ raw ≠ [] ∧
      file.length ≤ 1048576 ∧ file.map UInt8.toNat = raw ++ suffix := by
  unfold candidate at ok
  split at ok
  · contradiction
  rename_i count verified
  obtain ⟨book,methods,id,source,_,entry,linked,bytes⟩ := check_sound verified
  split at ok
  · contradiction
  rename_i raw generated
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i valid
  cases ok
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at valid
  obtain ⟨⟨nonempty,bound⟩,small⟩ := valid
  refine ⟨⟨book,methods,id,source,entry,linked,bytes⟩,raw,generated,?_,?_,?_⟩
  · intro empty
    subst raw
    contradiction
  · rw [List.length_map]
    exact bound
  · rw [List.map_map]
    apply List.map_congr_left (g := _root_.id) _ |>.trans (List.map_id _)
    intro x hx
    change (UInt8.ofNat x).toNat = x
    exact Nat.mod_eq_of_lt (of_decide_eq_true (List.all_eq_true.mp small x hx))

#print axioms candidate_sound
end Sator.OperaPipeline.Portable
