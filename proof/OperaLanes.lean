import Verdict

/-! Total lane behavior of a reviewed PTX schedule. A successful launch
    requires every active column to satisfy the source argument types.
    No condition is imposed on lanes outside the logical batch. -/
namespace Sator.OperaLanes
open Core Laws

def run (m : VerifySource.Method) (count : Nat) (data old : Env)
    (scratch : Nat → Env) (pred : Nat → Bool) (lane : Nat) :=
  TextBytes.runLane m.types m.body.code m.body.output count lane data old
    (scratch lane) (pred lane)

def outputs (m : VerifySource.Method) (count : Nat) (data old : Env) : Env :=
  fun lane => if lane < count then result m.body (Batch.column data count lane)
              else old lane

theorem batch {i : Verdict.Input} {book : VerifySource.Book} {m : VerifySource.Method}
    {file : List Nat} (accepted : Verdict.DirectDevice .ptx i book m file)
    (count : Nat) (data old : Env) (scratch : Nat → Env) (pred : Nat → Bool) :
    file = Verdict.deviceBytes .ptx m ∧
    (∀ lane, run m count data old scratch pred lane = none ↔
      lane < count ∧ ¬ Models (CAbi.context m.types) (Batch.column data count lane)) ∧
    (run m count data old scratch pred = some ∘ outputs m count data old ↔
      ∀ lane, lane < count → Models (CAbi.context m.types) (Batch.column data count lane)) := by
  obtain ⟨_,_,_,exactFile,active⟩ := Verdict.device_sound accepted
  have inactive (lane : Nat) (h : count ≤ lane) :
      run m count data old scratch pred lane = some (old lane) := by
    rw [run,TextBytes.inactive _ _ _ _ _ _ _ _ _ h,Batch.masked _ _ _ _ _ _ _ h]
  have traps (lane : Nat) : run m count data old scratch pred lane = none ↔
      lane < count ∧ ¬ Models (CAbi.context m.types) (Batch.column data count lane) := by
    by_cases h : lane < count
    · rw [run,TextBytes.trapped _ _ _ _ _ _ _ _ _ h, and_iff_right h]
    · simp [inactive lane (Nat.le_of_not_lt h),h]
  refine ⟨exactFile,traps,?_,?_⟩
  · intro ok lane h
    apply Classical.byContradiction
    intro bad
    have denied := (traps lane).mpr ⟨h,bad⟩
    rw [ok, Function.comp_apply] at denied
    contradiction
  · intro typed
    funext lane
    rw [Function.comp_apply,outputs]
    split
    · rename_i h
      exact active count lane data old (scratch lane) (pred lane) h (typed lane h)
    · rename_i h
      exact inactive lane (Nat.le_of_not_lt h)

#print axioms batch

end Sator.OperaLanes
