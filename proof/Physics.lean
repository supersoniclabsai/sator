import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! SI dimension vectors in the order m, kg, s, A, K, mol, cd.
    All statements about a physical law are conditional on its hypotheses.
    Magnitudes are exact real values, separate from machine arithmetic. -/
namespace Sator.Physics

abbrev Dim := Fin 7 → ℤ

/-- A coherent change of coordinates multiplies magnitudes by a positive
    factor, respects multiplication and fixes dimensionless quantities. -/
structure Scale where
  factor : Dim → ℝ
  pos : ∀ d, 0 < factor d
  unit : factor 0 = 1
  product : ∀ d e, factor (d + e) = factor d * factor e

def change (s : Scale) (d : Dim) (v : ℝ) := s.factor d * v

variable (s : Scale) (d e : Dim) (x y : ℝ)

theorem add_ok : change s d (x+y) = change s d x + change s d y := mul_add _ _ _
theorem sub_ok : change s d (x-y) = change s d x - change s d y := mul_sub _ _ _
theorem mul_ok : change s (d+e) (x*y) = change s d x * change s e y := by
  unfold change
  rw [s.product]
  ring

theorem div_ok (hy : y ≠ 0) :
    change s (d-e) (x/y) = change s d x / change s e y := by
  have h := s.product (d-e) e
  rw [sub_add_cancel] at h
  unfold change
  rw [h]
  have hp := s.pos e
  field_simp

theorem pow_ok (n : ℕ) : change s (n • d) (x^n) = (change s d x)^n := by
  induction n with
  | zero => simp [change, s.unit]
  | succ n ih => rw [pow_succ, pow_succ, succ_nsmul, mul_ok, ih]

theorem compare_le : change s d x ≤ change s d y ↔ x ≤ y :=
  mul_le_mul_iff_right₀ (s.pos d)

theorem compare_lt : change s d x < change s d y ↔ x < y :=
  mul_lt_mul_iff_right₀ (s.pos d)

theorem compare_eq : change s d x = change s d y ↔ x = y :=
  mul_right_inj' (ne_of_gt (s.pos d))

theorem log_ok (hx : 0 < x) : 0 < change s 0 x ∧
    Real.log (change s 0 x) = change s 0 (Real.log x) := by
  simp [change, s.unit, hx]

theorem exp_ok : Real.exp (change s 0 x) = change s 0 (Real.exp x) := by
  simp [change, s.unit]

theorem sqrt_ok (hx : 0 ≤ x) :
    0 ≤ change s (d+d) x ∧ Real.sqrt (change s (d+d) x) = change s d (Real.sqrt x) := by
  have hd := s.pos d
  unfold change
  rw [s.product]
  refine ⟨by positivity, ?_⟩
  rw [Real.sqrt_mul (by positivity : 0 ≤ s.factor d * s.factor d),
    Real.sqrt_mul_self hd.le]

/-- Distinguish a checked implication from a nonvacuous theory. The witness
    demonstrates simultaneous satisfiability of the complete premises. -/
def Consequence {α : Type} (domain claim : α → Prop) : Prop :=
  (∃ a, domain a) ∧ ∀ a, domain a → claim a

theorem verified {α : Type} {D P : α → Prop} {a : α}
    (witness : D a) (deduce : ∀ x, D x → P x) : Consequence D P :=
  ⟨⟨a,witness⟩,deduce⟩

theorem inconsistent {α : Type} {D P : α → Prop}
    (no : ∀ x, ¬D x) : ¬Consequence D P := by
  rintro ⟨⟨x,h⟩,_⟩
  exact no x h

/-- Only an ideal storage law is assumed. This has no chip-level power claim. -/
theorem half_voltage {energy : ℝ → ℝ} {c : ℝ}
    (storage : ∀ v, energy v = c*v^2/2) (v : ℝ) : energy (v/2) = energy v / 4 := by
  rw [storage, storage]
  ring

theorem thermal_monotone {k cold hot : ℝ} (kpos : 0 ≤ k) (temp : cold ≤ hot) :
    k*cold*Real.log 2 ≤ k*hot*Real.log 2 :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left temp kpos) (Real.log_nonneg (by norm_num))

#print axioms div_ok
#print axioms pow_ok
#print axioms compare_eq
#print axioms sqrt_ok
#print axioms verified
#print axioms inconsistent
#print axioms half_voltage
#print axioms thermal_monotone
end Sator.Physics
