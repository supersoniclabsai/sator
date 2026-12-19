import Std

/-! The signed magnitude is an observation of a fixed number of bits.
    Overflow in arithmetic is explicit. Conversions to lengths are checked. -/
namespace Sator.SignedWords

variable {w : Nat}

def checked (w : Nat) (n : Int) : Option (BitVec w) :=
  if -2 ^ (w - 1) ≤ n ∧ n < 2 ^ (w - 1) then some (.ofInt w n) else none

theorem literal (hw : 0 < w) {n : Int} {x : BitVec w}
    (h : checked w n = some x) : x.toInt = n := by
  unfold checked at h
  split at h
  · next bounds =>
    cases h
    exact BitVec.toInt_ofInt_eq_self hw bounds.1 bounds.2
  · contradiction

theorem range {n : Int} : checked w n = none ↔
    n < -2 ^ (w - 1) ∨ 2 ^ (w - 1) ≤ n := by
  simp only [checked]
  split <;> simp <;> omega

theorem encoding (x : BitVec w) : BitVec.ofInt w x.toInt = x := BitVec.ofInt_toInt

theorem signed (x y : BitVec w) :
    (x + y).toInt = (x.toInt + y.toInt).bmod (2^w) ∧
    (x - y).toInt = (x.toInt - y.toInt).bmod (2^w) ∧
    (x * y).toInt = (x.toInt * y.toInt).bmod (2^w) ∧
    (-x).toInt = (-x.toInt).bmod (2^w) :=
  ⟨BitVec.toInt_add x y, BitVec.toInt_sub, BitVec.toInt_mul x y, BitVec.toInt_neg⟩

theorem compare (x y : BitVec w) :
    (x.slt y ↔ x.toInt < y.toInt) ∧ (x.sle y ↔ x.toInt ≤ y.toInt) ∧
    (x.toInt = y.toInt ↔ x = y) :=
  ⟨BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le, BitVec.toInt_inj⟩

def magnitude (x : BitVec w) : BitVec w := if x.slt 0 then -x else x

theorem abs_rule (x : BitVec w) :
    (magnitude x).toInt =
      if x.toInt < 0 then (-x.toInt).bmod (2^w) else x.toInt := by
  simp [magnitude, BitVec.slt_iff_toInt_lt, apply_ite BitVec.toInt, BitVec.toInt_neg]

theorem widen (x : BitVec 32) : (x.signExtend 64).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le (by decide)

theorem low_bits (x : BitVec 64) :
    (x.setWidth 32).toNat = x.toNat % 2^32 := by
  simp

theorem wide_roundtrip (x : BitVec 32) :
    (x.signExtend 64).setWidth 32 = x := by bv_decide

theorem arithmetic_shift (x : BitVec w) (k : Nat) :
    (x.sshiftRight (k % w)).toInt = x.toInt >>> (k % w) :=
  BitVec.toInt_sshiftRight

theorem low_count (k : Nat) :
    (k % 2^32) % 32 = k % 32 ∧ (k % 2^32) % 64 = k % 64 :=
  ⟨Nat.mod_mod_of_dvd k (by decide), Nat.mod_mod_of_dvd k (by decide)⟩

def divide (x y : BitVec w) : Option (BitVec w × BitVec w) :=
  if y = 0 then none else some (x.sdiv y, x.srem y)

theorem zero_divisor (x y : BitVec w) : divide x y = none ↔ y = 0 := by
  simp [divide]

theorem truncates {x y q r : BitVec w} (h : divide x y = some (q, r)) :
    y ≠ 0 ∧ q.toInt = (x.toInt.tdiv y.toInt).bmod (2 ^ w) ∧
    r.toInt = x.toInt.tmod y.toInt := by
  unfold divide at h
  split at h
  · contradiction
  · next nz =>
    cases h
    exact ⟨nz, BitVec.toInt_sdiv _ _, BitVec.toInt_srem _ _⟩

theorem minimum32 :
    divide (BitVec.intMin 32) (-1) = some (BitVec.intMin 32, 0) := by decide

theorem minimum64 :
    divide (BitVec.intMin 64) (-1) = some (BitVec.intMin 64, 0) := by decide

def asNat (n : Int) : Option Nat := if n < 0 then none else some n.toNat
def asWord (w n : Nat) : Option (BitVec w) :=
  if n < 2 ^ w then some (.ofNat w n) else none

theorem nonnegative {n : Int} {m : Nat} : asNat n = some m ↔ n = (m : Int) := by
  simp only [asNat]
  split <;> simp <;> omega

theorem negative (n : Int) : asNat n = none ↔ n < 0 := by simp [asNat]

theorem no_truncation (n : Nat) (x : BitVec w) :
    asWord w n = some x ↔ n = x.toNat := by
  constructor
  · intro h
    unfold asWord at h
    split at h
    · next lt => cases h; simp [Nat.mod_eq_of_lt lt]
    · contradiction
  · rintro rfl
    simp [asWord, x.isLt]

theorem checked_signed {n : Nat} {x : BitVec w} (hw : 0 < w)
    (h : checked w n = some x) : asNat x.toInt = some n :=
  nonnegative.mpr (literal hw h)

theorem oversized (w n : Nat) : asWord w n = none ↔ 2 ^ w ≤ n := by simp [asWord]

theorem partial_sum (x y z : BitVec w) :
    ((x + y) + z).toInt = (x + (y + z)).toInt := by rw [BitVec.add_assoc]

theorem combine (xs ys : List (BitVec w)) (init : BitVec w) :
    (xs ++ ys).foldl (· + ·) init =
      (xs.foldl (· + ·) init) + (ys.foldl (· + ·) 0) := by
  have fold (s : List (BitVec w)) (a b : BitVec w) :
      s.foldl (· + ·) (a + b) = a + (s.foldl (· + ·) b) := by
    induction s generalizing b with
    | nil => rfl
    | cons x s ih => simp only [List.foldl_cons, BitVec.add_assoc, ih]
  rw [List.foldl_append, ← fold]
  simp

#print axioms literal
#print axioms signed
#print axioms compare
#print axioms arithmetic_shift
#print axioms truncates
#print axioms no_truncation
#print axioms checked_signed
#print axioms combine

end Sator.SignedWords
