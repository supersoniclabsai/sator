import Verdict

/-! Bind a concrete runtime observation to the independently read scalar
    entry. All values use the existing 32-bit ABI, including narrow widths. -/
namespace Sator.Observation
open Core Laws Verdict Interop

def valid : List Ty → List W → Bool
  | [], [] => true
  | .word :: ts, _ :: xs => valid ts xs
  | .bit :: ts, x :: xs => (x == 0 || x == 1) && valid ts xs
  | _, _ => false

theorem arguments {ts : List Ty} {xs : List W} (ok : valid ts xs) : ArgTypes ts xs := by
  induction ts generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .nil
    | cons _ _ => contradiction
  | cons t ts ih =>
    cases xs with
    | nil => cases t <;> contradiction
    | cons x xs =>
      cases t with
      | word => exact .cons True.intro (ih ok)
      | bit =>
        simp [valid] at ok
        exact .cons ok.1 (ih ok.2)

def matchesResult (c : Candidate) (args : List W) (value : W) : Bool :=
  valid c.root.types args && result c.root.body (params args) == value

theorem observation_sound {i : Input} {d : Data} {c : Candidate} {args : List W} {value : W}
    (ok : Accepted i d c) (seen : matchesResult c args value) :
    ArgTypes c.root.types args ∧ Well c.root.out value ∧
    result c.root.body (params args) = value ∧ result c.target (params args) = value := by
  simp only [matchesResult, Bool.and_eq_true, beq_iff_eq] at seen
  have typed := arguments seen.1
  have models := CAbi.arg_slots typed
  have gateOk := ok.2.1
  simp only [gate, Bool.and_eq_true] at gateOk
  have root : wellTyped c.root := by grind
  refine ⟨typed, ?_, seen.2, (ok.2.2.1 _ models).symm.trans seen.2⟩
  rw [← seen.2]
  exact types_sound root _ models

end Sator.Observation

#print axioms Sator.Observation.observation_sound
