import Std

/-! The natural successor case has a predecessor and never wraps. A checked
    equation may replace a pure total recurrence only after both cases hold. -/
namespace Sator.NaturalInduction

inductive Run (base : Nat) (step : Nat → Nat → Nat) : Nat → Nat → Prop where
  | zero : Run base step 0 base
  | succ (i v : Nat) : Run base step i v → Run base step (i + 1) (step (i + 1) v)

theorem verified (base : Nat) (step : Nat → Nat → Nat) (spec : Nat → Nat)
    (hz : base = spec 0) (hs : ∀ k, step (k + 1) (spec k) = spec (k + 1)) (i v : Nat) :
    Run base step i v ↔ v = spec i := by
  constructor
  · intro h
    induction h with
    | zero => exact hz
    | succ _ _ _ ih => rw [ih, hs]
  · rintro rfl
    induction i with
    | zero => rw [← hz]; exact .zero
    | succ i ih => rw [← hs]; exact .succ i _ ih

theorem combine (xs ys : List Nat) (init : Nat) :
    (xs ++ ys).foldl (· + ·) init =
      xs.foldl (· + ·) init + ys.foldl (· + ·) 0 := by
  have fold (s : List Nat) (a b : Nat) :
      s.foldl (· + ·) (a + b) = a + s.foldl (· + ·) b := by
    induction s generalizing b with
    | nil => rfl
    | cons x s ih => simp only [List.foldl_cons, Nat.add_assoc, ih]
  rw [List.foldl_append, ← fold, Nat.add_zero]

end Sator.NaturalInduction
