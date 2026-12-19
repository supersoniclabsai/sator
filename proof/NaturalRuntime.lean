import Std

/-! Decimal limbs for natural arithmetic. The proofs cover the decoded values,
    the representation bounds and the quotient correction. Storage, allocation
    and the native compiler are outside this model. -/
namespace Sator.NaturalRuntime

local notation "base" => (1000000000 : Nat)
abbrev Digit := Fin base
abbrev Limbs := List Digit

def value : Limbs → Nat
  | [] => 0
  | d :: ds => d.val + base * value ds

def canonical : Limbs → Prop
  | [] => True
  | d :: ds => 0 < value (d :: ds) ∧ canonical ds

def normalize : Limbs → Limbs
  | [] => []
  | d :: ds =>
    let tail := normalize ds
    if tail = [] ∧ d.val = 0 then [] else d :: tail

theorem value_normalize (xs : Limbs) : value (normalize xs) = value xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [normalize]
    split
    · rename_i h
      rw [h.1] at ih
      simp only [value, h.2] at *
      omega
    · simp only [value, ih]

theorem zero_iff {xs : Limbs} (h : canonical xs) : value xs = 0 ↔ xs = [] := by
  cases xs with
  | nil => simp [value]
  | cons x xs => exact iff_of_false (Nat.ne_of_gt h.1) (by simp)

theorem canonical_normalize (xs : Limbs) : canonical (normalize xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    simp only [normalize]
    split
    · trivial
    · rename_i h
      refine ⟨?_, ih⟩
      rw [value]
      by_cases hz : x.val = 0
      · have hn : value (normalize xs) ≠ 0 :=
          fun he => h ⟨(zero_iff ih).mp he, hz⟩
        omega
      · omega

theorem unique {xs ys : Limbs} (hx : canonical xs) (hy : canonical ys)
    (same : value xs = value ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact ((zero_iff hy).mp same.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact (zero_iff hx).mp same
    | cons y ys =>
      have a := x.isLt
      have b := y.isLt
      rw [value, value] at same
      have e : x = y := Fin.ext (by omega)
      have et := ih hx.2 hy.2 (by omega)
      rw [e, et]

theorem upper (xs : Limbs) : value xs < base ^ xs.length := by
  induction xs with
  | nil => decide
  | cons a as ih =>
    rw [List.length_cons, Nat.pow_succ', value]
    have := a.isLt
    omega

theorem lower {x : Digit} {xs : Limbs} (h : canonical (x :: xs)) :
    base ^ xs.length ≤ value (x :: xs) := by
  induction xs generalizing x with
  | nil => exact h.1
  | cons y ys ih =>
    have ht := ih h.2
    rw [List.length_cons, Nat.pow_succ', value]
    omega

theorem order_length {xs ys : Limbs} (hy : canonical ys) (h : xs.length < ys.length) :
    value xs < value ys := by
  cases ys with
  | nil => simp at h
  | cons y ys =>
    exact Nat.lt_of_lt_of_le (upper xs)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < base) (Nat.le_of_lt_succ h)) (lower hy))

theorem high_first {x y : Digit} {xs ys : Limbs} :
    value (x :: xs) < value (y :: ys) ↔
    value xs < value ys ∨ (value xs = value ys ∧ x < y) := by
  have := x.isLt
  have := y.isLt
  simp only [value, Fin.lt_def]
  omega

theorem four_limbs {xs : Limbs} (h : canonical xs) (n : 4 ≤ xs.length) : 2^64 ≤ value xs := by
  cases xs with
  | nil => simp at n
  | cons x xs =>
    have e : 3 ≤ xs.length := by simpa using n
    exact Nat.le_trans (by decide : 2^64 ≤ base^3)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) e) (lower h))

def low (n : Nat) : Digit := ⟨n % base, Nat.mod_lt n (by decide)⟩

def high (n : Nat) : Digit := low (n / base)

theorem split_digit {n : Nat} (h : n < base * base) :
    (low n).val + base * (high n).val = n := by
  have hn : n / base < base := Nat.div_lt_of_lt_mul h
  exact (show n % base + base * (n / base % base) = n by
    rw [Nat.mod_eq_of_lt hn, Nat.mod_add_div])

theorem accumulator (a b c d : Digit) :
    a.val + b.val * c.val + d.val < base * base ∧ base * base < 2^64 := by
  have := Nat.mul_le_mul (show b.val ≤ base - 1 by omega) (show c.val ≤ base - 1 by omega)
  have := a.isLt
  have := d.isLt
  omega

theorem head_tail (xs : Limbs) :
    value xs = (xs.headD 0).val + base * value xs.tail := by
  cases xs <;> rfl

-- Insert a terminal carry into the remaining output.
def carry : Limbs → Digit → Limbs
  | [], c => [c]
  | a :: as, c =>
    let n := a.val + c.val
    low n :: carry as (high n)

theorem carry_spec (xs : Limbs) (c : Digit) :
    value (carry xs c) = value xs + c.val := by
  induction xs generalizing c with
  | nil => simp [carry, value]
  | cons x xs ih =>
    have h := split_digit (show x.val + c.val < base * base by omega)
    simp only [carry, value, ih]
    omega

-- A row adds one digit times a list into an existing partial sum.
def row (factor : Digit) : Limbs → Limbs → Digit → Limbs
  | [], acc, c => carry acc c
  | d :: ds, acc, c =>
    let n := (acc.headD 0).val + factor.val * d.val + c.val
    low n :: row factor ds acc.tail (high n)

theorem row_spec (f : Digit) (xs acc : Limbs) (c : Digit) :
    value (row f xs acc c) = value acc + f.val * value xs + c.val := by
  induction xs generalizing acc c with
  | nil => simp [row, carry_spec, value]
  | cons x xs ih =>
    have h := split_digit (accumulator (acc.headD 0) f x c).1
    have e := head_tail acc
    simp only [row, value, ih, Nat.mul_add, Nat.mul_left_comm f.val base]
    omega

def add (xs ys : Limbs) := normalize (row 1 ys xs 0)

theorem add_spec (xs ys : Limbs) : value (add xs ys) = value xs + value ys := by
  simp [add, value_normalize, row_spec]

-- Process the low multiplier digit first. Once a row is complete, the
-- lowest output digit is final. All future rows only update its tail.
def product : Limbs → Limbs → Limbs → Limbs
  | [], _, acc => acc
  | x :: xs, ys, acc =>
    let next := row x ys acc 0
    next.headD 0 :: product xs ys next.tail

theorem product_acc (xs ys acc : Limbs) :
    value (product xs ys acc) = value acc + value xs * value ys := by
  induction xs generalizing acc with
  | nil => simp [product, value]
  | cons x xs ih =>
    have equation := head_tail (row x ys acc 0)
    rw [row_spec, Fin.val_zero, Nat.add_zero] at equation
    simp only [product, value, ih, Nat.add_mul, Nat.mul_assoc]
    omega

theorem product_spec (xs ys : Limbs) :
    value (normalize (product xs ys [])) = value xs * value ys := by
  simp only [value_normalize, product_acc, value, Nat.zero_add]

theorem top_digits (suffix most : Limbs) :
    value (suffix ++ most) / base ^ suffix.length = value most := by
  have expansion : value (suffix ++ most) = value suffix + base ^ suffix.length * value most := by
    induction suffix with
    | nil => simp [value]
    | cons x xs ih =>
      simp only [List.cons_append, value, ih, List.length_cons, Nat.pow_succ',
        Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [expansion, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt (upper suffix), Nat.zero_add]

-- A difference tracks the debt as a borrow at the next higher position.
def debt (y : Nat) (b : Bool) := y + b.toNat

def subtract : Limbs → Limbs → Bool → Limbs
  | [], _, _ => []
  | x :: xs, ys, b =>
    let sub := debt (ys.headD 0).val b
    low (base + x.val - sub) :: subtract xs ys.tail (decide (x.val < sub))

theorem subtract_spec (xs ys : Limbs) (b : Bool)
    (enough : debt (value ys) b ≤ value xs) :
    value (subtract xs ys b) = value xs - debt (value ys) b := by
  induction xs generalizing ys b with
  | nil =>
    simp only [subtract, value]
    omega
  | cons x xs ih =>
    let sub := debt (ys.headD 0).val b
    have lim : sub ≤ base := by
      unfold sub debt
      cases b <;> simp <;> omega
    have relation : debt (value ys) b = sub + base * value ys.tail := by
      rw [debt, head_tail ys]
      unfold sub debt
      omega
    rw [value, relation] at enough
    simp only [subtract, value, relation]
    change (base + x.val - sub) % base +
      base * value (subtract xs ys.tail (decide (x.val < sub))) =
      x.val + base * value xs - (sub + base * value ys.tail)
    by_cases h : x.val < sub
    · rw [decide_eq_true h, ih ys.tail true (by simp [debt]; omega)]
      simp [debt]
      omega
    · rw [decide_eq_false h, ih ys.tail false (by simp [debt]; omega)]
      simp [debt]
      omega

def truncated (xs ys : Limbs) :=
  if value xs ≤ value ys then [] else normalize (subtract xs ys false)

theorem truncated_spec (xs ys : Limbs) :
    value (truncated xs ys) = value xs - value ys := by
  unfold truncated
  split
  · rw [value]
    omega
  · rw [value_normalize, subtract_spec _ _ _ (by simp [debt]; omega)]
    simp [debt]

-- The two leading divisor digits are D / s, with s the scale of the suffix.
def estimate (n d s : Nat) := min (base - 1) (n / s / (d / s))

theorem estimate_bound {n d s : Nat} (hs : 0 < s) (hv : base ≤ d / s)
    (hn : n < base * d) :
    let q := estimate n d s
    q < base ∧ q * d ≤ n + d ∧ n < (q + 1) * d := by
  let v := d / s
  let p := s * v
  have vb : base ≤ v := hv
  have hp : 0 < p := Nat.mul_pos hs (by omega)
  have pd : p ≤ d := Nat.mul_div_le d s
  have hd : 0 < d := Nat.lt_of_lt_of_le hp pd
  have e : estimate n d s = min (base - 1) (n / p) := by
    unfold estimate
    rw [Nat.div_div_eq_div_mul]
  rw [e]
  let q := min (base - 1) (n / p)
  have qb : q < base := by unfold q; omega
  have qp : q * p ≤ n := (Nat.le_div_iff_mul_le hp).mp (Nat.min_le_right _ _)
  have qr : q * (d % s) ≤ d := by
    have step := Nat.mul_le_mul (show q ≤ v by omega) (Nat.le_of_lt (Nat.mod_lt d hs))
    rw [Nat.mul_comm v s] at step
    exact Nat.le_trans step pd
  refine ⟨qb, ?_, ?_⟩
  · have encoded : p + d % s = d := Nat.div_add_mod d s
    have h := Nat.add_le_add qp qr
    rw [← Nat.mul_add, encoded] at h
    exact h
  · by_cases h : base - 1 ≤ n / p
    · rw [Nat.min_eq_left h]
      exact hn
    · rw [Nat.min_eq_right (by omega)]
      have next := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (n / p))
      exact Nat.lt_of_lt_of_le next (Nat.mul_le_mul_left _ pd)

def corrected (n d s : Nat) :=
  let q := estimate n d s
  if n < q * d then q - 1 else q

theorem correction_exact {n d s : Nat} (hs : 0 < s) (hv : base ≤ d / s)
    (hn : n < base * d) : corrected n d s = n / d := by
  obtain ⟨_,lo,hi⟩ := estimate_bound hs hv hn
  simp only [corrected]
  split
  · rename_i h
    have pos : 0 < estimate n d s := by
      by_cases z : estimate n d s = 0
      · rw [z, Nat.zero_mul] at h
        omega
      · omega

    apply Eq.symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul, Nat.one_mul]
      omega
    · rwa [Nat.sub_add_cancel pos]
  · exact (Nat.div_eq_of_lt_le (by omega) hi).symm

theorem prefix_bounds {n d k : Nat} (lowerBound : base * base ^ k ≤ d)
    (upperBound : d < base ^ k * (base * base)) (hn : n < base * d) :
    base ≤ d / base ^ k ∧ d / base ^ k < base * base ∧
    n / base ^ k < base * base * base ∧ base * base * base < 2^128 := by
  have hs : 0 < base ^ k := Nat.pow_pos (by decide)
  refine ⟨(Nat.le_div_iff_mul_le hs).mpr lowerBound, ?_, ?_, by decide⟩
  · rw [Nat.mul_comm] at upperBound
    exact (Nat.div_lt_iff_lt_mul hs).mpr upperBound
  · apply (Nat.div_lt_iff_lt_mul hs).mpr
    have h := Nat.mul_lt_mul_of_pos_left upperBound (by decide : 0 < base)
    exact Nat.lt_trans hn (by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h)

theorem long_digit {n d s : Nat} (hs : 0 < s) (hv : base ≤ d / s)
    (hn : n < base * d) :
    let q := corrected n d s
    q < base ∧ n - q * d = n % d ∧ n - q * d < d := by
  have hd : 0 < d := by
    by_cases h : d = 0
    · simp [h] at hn
    · omega
  rw [correction_exact hs hv hn]
  have rem : n - n / d * d = n % d := by rw [Nat.mul_comm, ← Nat.mod_eq_sub_mul_div]
  exact ⟨(Nat.div_lt_iff_lt_mul hd).mpr hn, rem, rem ▸ Nat.mod_lt n hd⟩

-- One new digit is read from the high end. The accumulator represents the
-- quotient prefix and the prior remainder. The exact local quotient is
-- computed by either one word division or the preceding corrected estimate.
def step (d : Nat) (state : Nat × Nat) (digit : Digit) : Nat × Nat :=
  let n := state.2 * base + digit.val
  (state.1 * base + n / d, n % d)

theorem window {r d : Nat} (digit : Digit) (h : r < d) :
    r * base + digit.val < base * d := by omega

theorem step_spec (digit : Digit) {a d q r : Nat} (hd : 0 < d)
    (h : a = r + d * q) (hr : r < d) :
    let next := step d (q, r) digit
    a * base + digit.val = next.2 + d * next.1 ∧
    next.2 < d ∧ (r * base + digit.val) / d < base := by
  have lowBound := (Nat.div_lt_iff_lt_mul hd).mpr (window digit hr)
  refine ⟨?_, Nat.mod_lt _ hd, lowBound⟩
  simp only [step, h, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  have exactDiv := Nat.mod_add_div (r * base + digit.val) d
  omega

def divide (d : Nat) : Limbs → Nat × Nat
  | [] => (0, 0)
  | x :: xs => step d (divide d xs) x

theorem divide_invariant {d : Nat} (hd : 0 < d) (xs : Limbs) :
    value xs = (divide d xs).2 + d * (divide d xs).1 ∧ (divide d xs).2 < d := by
  induction xs with
  | nil => simpa [value, divide] using hd
  | cons x xs ih =>
    have next := step_spec x hd ih.1 ih.2
    rw [divide, value, Nat.add_comm, Nat.mul_comm]
    exact ⟨next.1, next.2.1⟩

def checked (xs : Limbs) (d : Nat) : Option (Nat × Nat) :=
  if d = 0 then none else some (divide d xs)

theorem zero_failure (xs : Limbs) : checked xs 0 = none := rfl

theorem checked_spec (xs : Limbs) {d : Nat} (hd : 0 < d) :
    checked xs d = some (value xs / d, value xs % d) := by
  have ⟨h, small⟩ := divide_invariant hd xs
  obtain ⟨hq, hr⟩ := (Nat.div_mod_unique hd).mpr ⟨h.symm, small⟩
  simp [checked, Nat.ne_of_gt hd, hq, hr]

theorem decimal_block {acc : Nat} (h : acc < 100000000) (d : Fin 10) :
    acc * 10 + d.val < base ∧ base < 2^32 := by omega

theorem inline_pair (a b : Fin (2^32)) :
    a.val + 2^32 * b.val < 2^64 := by omega

end Sator.NaturalRuntime
