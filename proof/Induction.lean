import Std

/-! Big-step semantics for a primitive U32 recurrence with fixed captures.
    Every input has an execution and its only possible result is the
    proposed closed form, once the two local equations have been proved. -/
namespace Sator.Induction

abbrev W := BitVec 32
inductive Run (base : W) (step : W → W → W) : W → W → Prop where
  | zero : Run base step 0 base
  | succ (i v : W) : i ≠ 0 → Run base step (i - 1) v → Run base step i (step i v)

theorem verified (base : W) (step : W → W → W) (spec : W → W)
    (hz : base = spec 0) (hs : ∀ i, step i (spec (i - 1)) = spec i) (i v : W) :
    Run base step i v ↔ v = spec i := by
  constructor
  · intro h
    induction h with
    | zero => exact hz
    | succ i v _ _ ih => rw [ih, hs]
  · rintro rfl
    induction i using WellFounded.induction (measure (fun x : W => x.toNat)).wf with
    | h i ih =>
      by_cases h : i = 0
      · rw [h, ← hz]
        exact .zero
      · have lt : (i - 1).toNat < i.toNat := by
          have nz : i.toNat ≠ 0 := by
            intro e
            exact h (BitVec.eq_of_toNat_eq e)
          have pos : (1 : W) ≤ i := by
            change 1 ≤ i.toNat
            omega
          rw [BitVec.toNat_sub_of_le pos]
          change i.toNat - 1 < i.toNat
          omega
        rw [← hs i]
        exact .succ i _ h (ih (i - 1) lt)

end Sator.Induction
