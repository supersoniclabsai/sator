import TensorEngine

/-! Host decision model for examples/tensor_engine/digits.sator.
The rows are arbitrary. These results concern the score and the selection
rule, independently of the chosen prototypes, training and code generation. -/
namespace Sator.TensorDecision

open Sator.TensorEngine

def halves (x w : Bits) : Nat :=
  count (agree x w) 0 32 + count (agree x w) 32 32

theorem halves_exact (x w : Bits) : halves x w = count (agree x w) 0 64 :=
  (TensorEngine.partition (agree x w) 0 32 32).symm

theorem halves_fit (x w : Bits) :
    count (agree x w) 0 32 < 2 ^ 6 ∧ count (agree x w) 32 32 < 2 ^ 6 ∧
    halves x w < 2 ^ 7 := by
  rw [halves_exact]
  exact ⟨fits _ _ 3, fits _ _ 3, fits _ _ 4⟩

theorem signed_score (x w : Bits) :
    2 * (halves x w : Int) - 64 = bipolar (agree x w) 0 64 := by
  rw [halves_exact]
  exact bipolar_score _ _ 64

theorem positive_iff (x w : Bits) : 0 < bipolar (agree x w) 0 64 ↔ 32 < halves x w := by
  rw [← signed_score]
  omega

-- Row addresses are bank-major. A valid pair always names one of the
-- sixty scores, and distinct pairs cannot share a row.
theorem row_address {b d : Nat} (hb : b < 6) (hd : d < 10) :
    b * 10 + d < 60 ∧ (b * 10 + d) / 10 = b ∧ (b * 10 + d) % 10 = d := by
  omega

def bankMax (rows : Nat → Nat) (digit : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => max (bankMax rows digit b) (rows (b * 10 + digit))

def strongest (rows : Nat → Nat) (digit : Nat) := bankMax rows digit 6

theorem bank_bound (rows : Nat → Nat) (d n b : Nat) (hb : b < n) :
    rows (b * 10 + d) ≤ bankMax rows d n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bankMax]
    by_cases last : b = n
    · subst b
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem bank_attained (rows : Nat → Nat) (d n : Nat) :
    ∃ b < n + 1, bankMax rows d (n + 1) = rows (b * 10 + d) := by
  induction n with
  | zero => exact ⟨0, by decide, by simp [bankMax]⟩
  | succ n ih =>
    rw [bankMax]
    by_cases h : bankMax rows d (n + 1) ≤ rows ((n + 1) * 10 + d)
    · exact ⟨n + 1, by omega, Nat.max_eq_right h⟩
    · obtain ⟨b, hb, eq⟩ := ih
      exact ⟨b, by omega, (Nat.max_eq_left (Nat.le_of_not_ge h)).trans eq⟩

theorem strongest_spec (rows : Nat → Nat) (d : Nat) :
    (∃ b < 6, strongest rows d = rows (b * 10 + d)) ∧
    ∀ b < 6, rows (b * 10 + d) ≤ strongest rows d :=
  ⟨bank_attained rows d 5, fun b hb => bank_bound rows d 6 b hb⟩

-- The pair is (prediction, best). The initial best is zero, so the first
-- iteration need not update the pair when the first score is zero.
def scan (value : Nat → Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let prior := scan value n
    if value n > prior.2 then (n, value n) else prior

theorem first_maximum (value : Nat → Nat) (n : Nat) :
    let winner := scan value (n + 1)
    winner.1 < n + 1 ∧ winner.2 = value winner.1 ∧
    ∀ d < n + 1, value d ≤ winner.2 ∧ (value d = winner.2 → winner.1 ≤ d) := by
  induction n with
  | zero =>
    cases h : value 0 <;> simp [scan, h, Nat.lt_one_iff]
  | succ n ih =>
    obtain ⟨inRange, attained, optimal⟩ := ih
    rw [scan]
    dsimp only
    split
    · refine ⟨by omega, rfl, ?_⟩
      intro d hd
      by_cases last : d = n + 1
      · subst d
        exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩
      · have h := (optimal d (by omega)).1
        omega
    · refine ⟨by omega, attained, ?_⟩
      intro d hd
      by_cases last : d = n + 1
      · subst d
        omega
      · exact optimal d (by omega)

def predict (rows : Nat → Nat) := (scan (strongest rows) 10).1

theorem predict_spec (rows : Nat → Nat) :
    predict rows < 10 ∧ ∀ d < 10,
      strongest rows d ≤ strongest rows (predict rows) ∧
      (strongest rows d = strongest rows (predict rows) → predict rows ≤ d) := by
  obtain ⟨lt, eq, best⟩ := first_maximum (strongest rows) 9
  rw [eq] at best
  exact ⟨lt, best⟩

theorem all_zero (rows : Nat → Nat) (zero : ∀ i < 60, rows i = 0) : predict rows = 0 := by
  have h (d : Nat) (hd : d < 10) : strongest rows d = 0 := by
    obtain ⟨b, hb, eq⟩ := (strongest_spec rows d).1
    exact eq.trans (zero _ (row_address hb hd).1)
  obtain ⟨lt, best⟩ := predict_spec rows
  exact Nat.eq_zero_of_le_zero ((best 0 (by decide)).2 ((h 0 (by decide)).trans (h _ lt).symm))

-- The selected digit has a prototype attaining the greatest signed dot
-- product of all sixty rows. No smaller digit can have that same score.
theorem decision (image : Bits) (weights : Nat → Bits) :
    let rows := fun i => halves image (weights i)
    let dot := fun b d => bipolar (agree image (weights (b * 10 + d))) 0 64
    let winner := predict rows
    winner < 10 ∧ ∃ bank < 6, ∀ b < 6, ∀ d < 10,
      dot b d ≤ dot bank winner ∧ (dot b d = dot bank winner → winner ≤ d) := by
  intro rows dot winner
  obtain ⟨lt, best⟩ := predict_spec rows
  obtain ⟨bank, hb, hit⟩ := (strongest_spec rows winner).1
  refine ⟨lt, bank, hb, ?_⟩
  intro b h d hd
  have bound := (strongest_spec rows d).2 b h
  have hbest := best d hd
  change strongest rows d ≤ strongest rows winner ∧
    (strongest rows d = strongest rows winner → winner ≤ d) at hbest
  have scale (k i : Nat) : dot k i = 2 * (rows (k * 10 + i) : Int) - 64 :=
    (signed_score _ _).symm
  rw [scale, scale]
  omega

end Sator.TensorDecision
