import Inference

/-! Masks for arithmetic over 32-bit residues. Leading zeroes follow from
    a saturated unsigned upper bound. Trailing zeroes follow by divisibility
    independently of unsigned overflow or underflow. -/
namespace Sator.ArithmeticMasks
open Core Inference

/-- The host saturates to a word before counting leading zeroes. -/
def capped (bound : Nat) : W := BitVec.ofNat 32 (min bound (2^32 - 1))

def leading (bound : Nat) : W :=
  BitVec.ofNat 32 (2 ^ (32 - (capped bound).clz.toNat) - 1)

def trailing (n : Nat) : W := ~~~ BitVec.ofNat 32 (2^n - 1)

def interval (bound n : Nat) : W := leading bound &&& trailing (min n 32)

theorem fits_leading {x : W} {bound : Nat} (h : x.toNat ≤ bound) :
    Fits x (leading bound) := by
  have exactBound : (capped bound).toNat = min bound (2^32 - 1) := by
    rw [capped, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have le : x.toNat ≤ (capped bound).toNat := by rw [exactBound]; have := x.isLt; omega
  have lt := Nat.lt_of_le_of_lt le BitVec.toNat_lt_two_pow_sub_clz
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [leading, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    hi, decide_true, Bool.true_and]
  by_cases hbit : i < 32 - (capped bound).clz.toNat
  · simp [hbit]
  · have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hbit)
    have z : x.getLsbD i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt pow)
    simp [z]

/-- A raw input matching a mask shares its guaranteed low zeroes. -/
theorem divides {x a : W} (h : Fits x a) : 2 ^ a.ctz.toNat ∣ x.toNat := by
  apply Nat.dvd_of_mod_eq_zero
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases low : i < a.ctz.toNat
  · have z : a.toNat.testBit i = false := BitVec.getLsbD_false_of_lt_ctz low
    rw [← h, BitVec.toNat_and, Nat.testBit_and, z]
    simp
  · simp [low]

theorem fits_trailing {x : W} {n : Nat} (d : 2 ^ n ∣ x.toNat) :
    Fits x (trailing n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [trailing, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
  by_cases low : i < n
  · have z := congrArg (fun a : Nat => a.testBit i) (Nat.mod_eq_zero_of_dvd d)
    simp [Nat.testBit_mod_two_pow, low] at z
    have h : x.getLsbD i = false := z
    simp [h]
  · simp [low]

theorem two_masks {x a b : W} (ha : Fits x a) (hb : Fits x b) : Fits x (a &&& b) := by
  unfold Fits at *
  rw [← BitVec.and_assoc, ha, hb]

theorem modular {x : W} {n full : Nat}
    (residue : x.toNat = full % 2^32) (d : 2 ^ n ∣ full) :
    Fits x (trailing (min n 32)) := by
  apply fits_trailing
  apply Nat.dvd_of_mod_eq_zero
  rw [residue, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.min_le_right n 32))]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left n 32)) d)

theorem fits_interval {x : W} {n full bound : Nat}
    (residue : x.toNat = full % 2^32) (le : full ≤ bound) (d : 2 ^ n ∣ full) :
    Fits x (interval bound n) := by
  apply two_masks _ (modular residue d)
  apply fits_leading
  exact residue.symm ▸ Nat.le_trans (Nat.mod_le full _) le

def common (a b : W) := min a.ctz.toNat b.ctz.toNat

theorem both {x y a b : W} (hx : Fits x a) (hy : Fits y b) :
    2 ^ common a b ∣ x.toNat ∧ 2 ^ common a b ∣ y.toNat :=
  ⟨Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left _ _)) (divides hx),
   Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_right _ _)) (divides hy)⟩

def add (a b : W) : W :=
  if a &&& b = 0 then a ||| b else interval (a.toNat + b.toNat) (common a b)

theorem addition {x y a b : W} (hx : Fits x a) (hy : Fits y b) :
    Fits (x + y) (add a b) := by
  unfold add
  split
  · next sep =>
      rw [BitVec.add_eq_or_of_and_eq_zero x y (disjoint hx hy sep)]
      exact (bitwise hx hy).2.1
  · obtain ⟨dx, dy⟩ := both hx hy
    exact fits_interval (BitVec.toNat_add x y)
      (Nat.add_le_add (BitVec.le_def.mp (bounds hx)) (BitVec.le_def.mp (bounds hy)))
      (Nat.dvd_add dx dy)

def sub (a b : W) : W := trailing (min (common a b) 32)

theorem subtraction {x y a b : W} (hx : Fits x a) (hy : Fits y b) :
    Fits (x - y) (sub a b) := by
  obtain ⟨dx, dy⟩ := both hx hy
  have bound : 2 ^ min (common a b) 32 ∣ 2^32 :=
    Nat.pow_dvd_pow 2 (Nat.min_le_right _ _)
  have dh := Nat.pow_dvd_pow 2 (Nat.min_le_left (common a b) 32)
  apply fits_trailing
  apply Nat.dvd_of_mod_eq_zero
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ bound]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_sub bound (Nat.dvd_trans dh dy))
    (Nat.dvd_trans dh dx))

def mul (a b : W) : W :=
  interval (a.toNat * b.toNat) (a.ctz.toNat + b.ctz.toNat)

theorem multiplication {x y a b : W} (hx : Fits x a) (hy : Fits y b) :
    Fits (x * y) (mul a b) := by
  unfold mul
  apply fits_interval (BitVec.toNat_mul x y)
    (Nat.mul_le_mul (BitVec.le_def.mp (bounds hx)) (BitVec.le_def.mp (bounds hy)))
  rw [Nat.pow_add]
  exact Nat.mul_dvd_mul (divides hx) (divides hy)

/-- Even a mask with one possible bit need not denote a constant. Its
    operand is either zero or that power of two, so scaling shifts the
    mask exactly and preserves its holes. -/
theorem scale {x y a : W} {k : Nat} (hx : Fits x a)
    (hy : Fits y (BitVec.twoPow 32 k)) : Fits (x * y) (a <<< k) := by
  rw [Fits, BitVec.and_twoPow] at hy
  unfold Fits at *
  split at hy
  · rw [← hy, BitVec.mul_twoPow_eq_shiftLeft, ← BitVec.shiftLeft_and_distrib, hx]
  · rw [← hy]
    simp

theorem scale_left {x y b : W} {k : Nat} (hx : Fits x (BitVec.twoPow 32 k))
    (hy : Fits y b) : Fits (x * y) (b <<< k) := by
  rw [BitVec.mul_comm]
  exact scale hy hx

#print axioms fits_leading
#print axioms divides
#print axioms fits_trailing
#print axioms modular
#print axioms fits_interval
#print axioms addition
#print axioms subtraction
#print axioms multiplication
#print axioms scale
#print axioms scale_left
end Sator.ArithmeticMasks
