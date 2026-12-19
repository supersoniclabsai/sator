import Core

/-! Logical widths use 32-bit transport. These proofs relate the masked
scalar operations to genuine width-indexed BitVec operations. -/
namespace Sator.Widths

open Sator.Core

def extend (x : BitVec n) : W := x.setWidth 32

def mask (n : Nat) : W := extend (BitVec.allOnes n)

def trim (n : Nat) (x : W) := x &&& mask n

theorem mask_value {n : Nat} (h : n ≤ 32) : (mask n).toNat = 2^n - 1 := by
  simp only [mask, extend, BitVec.toNat_setWidth_of_le h, BitVec.toNat_allOnes]

theorem trim_correct (n : Nat) (x : W) : trim n x = extend (x.setWidth n) := by
  ext i hi
  simp [trim, mask, extend, BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem hi, Bool.and_comm]

theorem trim_extended {n : Nat} (h : n ≤ 32) (x : BitVec n) : trim n (extend x) = extend x := by
  rw [trim_correct]
  simp only [extend, BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_eq]

theorem extended_injective {n : Nat} (h : n ≤ 32) (x y : BitVec n) :
    extend x = extend y ↔ x = y := by
  constructor
  · intro same
    have lowered := congrArg (BitVec.setWidth n) same
    simpa only [extend, BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_eq] using lowered
  · exact congrArg extend

/-- The law domain remains complete despite the wider physical input. -/
theorem all_inputs {n : Nat} (h : n ≤ 32) (P : W → Prop) :
    (∀ raw : W, P (trim n raw)) ↔ ∀ x : BitVec n, P (extend x) := by
  constructor
  · intro test x
    simpa only [trim_extended h] using test (extend x)
  · intro test raw
    rw [trim_correct]
    exact test _

theorem literal_fits {n k : Nat} (h : n ≤ 32) (fits : k < 2 ^ n) :
    extend (BitVec.ofNat n k) = BitVec.ofNat 32 k :=
  BitVec.setWidth_ofNat_of_le_of_lt h fits

theorem cast_word {n m : Nat} (small : m ≤ 32) (x : BitVec n) :
    trim m (extend x) = extend (x.setWidth m) := by
  rw [trim_correct]
  simp only [extend, BitVec.setWidth_setWidth_of_le _ small]

theorem arithmetic {n : Nat} (h : n ≤ 32) (x y : BitVec n) :
    trim n (Op.add.eval (extend x) (extend y)) = extend (x + y) ∧
    trim n (Op.sub.eval (extend x) (extend y)) = extend (x - y) ∧
    trim n (Op.mul.eval (extend x) (extend y)) = extend (x * y) := by
  simp only [trim_correct, extend, Op.eval, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add,
    BitVec.setWidth_add _ _ h, BitVec.setWidth_mul _ _ h, BitVec.setWidth_not h,
    BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_ofNat_of_le h, BitVec.setWidth_eq]
  repeat' first | constructor | rfl

theorem bitwise (x y : BitVec n) :
    Op.band.eval (extend x) (extend y) = extend (x &&& y) ∧
    Op.bor.eval (extend x) (extend y) = extend (x ||| y) ∧
    Op.bxor.eval (extend x) (extend y) = extend (x ^^^ y) := by
  simp [Op.eval, extend]

theorem comparisons {n : Nat} (h : n ≤ 32) (x y : BitVec n) :
    (extend x = extend y ↔ x = y) ∧
    (extend x ≠ extend y ↔ x ≠ y) ∧
    (extend x < extend y ↔ x < y) ∧
    (extend x ≤ extend y ↔ x ≤ y) ∧
    (extend x > extend y ↔ x > y) ∧
    (extend x ≥ extend y ↔ x ≥ y) :=
  ⟨extended_injective h x y, not_congr (extended_injective h x y),
   BitVec.setWidth_lt_setWidth_iff_of_le h, BitVec.setWidth_le_setWidth_iff_of_le h,
   BitVec.setWidth_lt_setWidth_iff_of_le h, BitVec.setWidth_le_setWidth_iff_of_le h⟩

theorem left_shift {n : Nat} (h : n ≤ 32) (x : BitVec n) (k : Nat) :
    trim n (Op.mul.eval (extend x) (BitVec.twoPow 32 k)) = extend (x <<< k) := by
  simp only [Op.eval, trim_correct, extend, BitVec.mul_twoPow_eq_shiftLeft,
    BitVec.setWidth_shiftLeft_of_le h, BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_eq]

/-- Portable right-shift expansion. The choice is wired as zero on an equal
mask test and the destination bit on a nonzero test. -/
def part (x : W) (src dst : Nat) : W :=
  if x &&& BitVec.twoPow 32 src = 0 then 0 else BitVec.twoPow 32 dst

theorem part_bit (x : W) {src dst : Nat} (hs : src < 32) (hd : dst < 32) (i : Nat) :
    (part x src dst).getLsbD i = (decide (dst = i) && x.getLsbD src) := by
  have nz : BitVec.twoPow 32 src ≠ 0 := by
    intro eq
    have bitAt := congrArg (fun w : W => w.getLsbD src) eq
    simp [hs] at bitAt
  unfold part
  rw [BitVec.and_twoPow]
  cases h : x.getLsbD src with
  | false => simp
  | true =>
    rw [ite_eq_left rfl, ite_eq_right nz, BitVec.getLsbD_twoPow]
    simp [hd]

def pieces (x : W) (k : Nat) : Nat → W
  | 0 => 0
  | count+1 => pieces x k count ||| part x (k + count) count

theorem pieces_bit (x : W) (k count i : Nat) (h : k + count ≤ 32) :
    (pieces x k count).getLsbD i = (decide (i < count) && x.getLsbD (k+i)) := by
  induction count with
  | zero => simp [pieces]
  | succ count ih =>
    rw [pieces, BitVec.getLsbD_or, ih (by omega), part_bit x (by omega) (by omega)]
    by_cases eq : count = i
    · subst i
      simp
    · have lt : i < count+1 ↔ i < count := by omega
      simp [eq, lt]

theorem right_shift {n k : Nat} (h : n ≤ 32) (legal : k < n) (x : BitVec n) :
    pieces (extend x) k (n - k) = extend (x >>> k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  rw [pieces_bit _ _ _ _ (by omega)]
  simp only [extend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases kept : i < n - k
  · have src : k + i < 32 := by omega
    have dst : i < 32 := by omega
    simp [kept, src, dst]
  · have missing : x.getLsbD (k + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [missing]

#print axioms mask_value
#print axioms all_inputs
#print axioms literal_fits
#print axioms cast_word
#print axioms arithmetic
#print axioms bitwise
#print axioms comparisons
#print axioms left_shift
#print axioms right_shift

end Sator.Widths
