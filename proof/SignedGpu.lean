import SignedWords

/-! Integer obligations for GPU workers with a low-word-first ABI.
    Values are bit patterns. Device instructions, driver calls and floating
    rounding are outside this model. -/
namespace Sator.SignedGpu

variable {w : Nat}

/-- Both the unsigned transport and signed code keep the same bits. -/
def magnitude (x : BitVec w) := if x.msb then 0 - x else x

theorem magnitude_agrees (x : BitVec w) : magnitude x = SignedWords.magnitude x := by
  simp [magnitude, SignedWords.magnitude, BitVec.slt_zero_eq_msb]

theorem magnitude_abs (x : BitVec w) : magnitude x = x.abs := by
  rfl

theorem divisor_nonzero {y : BitVec w} (nz : y ≠ 0) : magnitude y ≠ 0 := by
  unfold magnitude
  split
  · simpa [BitVec.neg_eq_zero_iff] using nz
  · exact nz

theorem output_sign (x : BitVec w) :
    (if x.msb then -((magnitude x).toNat : Int) else ((magnitude x).toNat : Int)) = x.toInt := by
  rw [magnitude_abs, BitVec.toNat_abs, BitVec.toInt_eq_msb_cond]
  have hx := x.isLt
  cases x.msb <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- Take the zero exit before either unsigned operation. -/
def unsignedPair (x y : BitVec w) : Option (BitVec w × BitVec w) :=
  if y = 0 then none
  else
    let q := (magnitude x).udiv (magnitude y)
    let r := magnitude x % magnitude y
    some (if x.msb != y.msb then 0 - q else q, if x.msb then 0 - r else r)

theorem unsigned_pair (x y : BitVec w) :
    unsignedPair x y = SignedWords.divide x y := by
  unfold unsignedPair SignedWords.divide
  split
  · rfl
  · rw [BitVec.sdiv_eq, BitVec.srem_eq]
    cases hx : x.msb <;> cases hy : y.msb <;> simp [magnitude, hx, hy]

theorem quotient_remainder {x y q r : BitVec w}
    (h : unsignedPair x y = some (q, r)) :
    magnitude y ≠ 0 ∧ q.toInt = (x.toInt.tdiv y.toInt).bmod (2 ^ w) ∧
    r.toInt = x.toInt.tmod y.toInt := by
  rw [unsigned_pair] at h
  obtain ⟨nz, result⟩ := SignedWords.truncates h
  exact ⟨divisor_nonzero nz, result⟩

theorem failure (x y : BitVec w) : unsignedPair x y = none ↔ y = 0 := by
  rw [unsigned_pair, SignedWords.zero_divisor]

theorem minimum_words :
    unsignedPair (.intMin 32) (-1) = some (.intMin 32, 0) ∧
    unsignedPair (.intMin 64) (-1) = some (.intMin 64, 0) ∧
    magnitude (.intMin 32) = .intMin 32 ∧ magnitude (.intMin 64) = .intMin 64 := by
  rw [unsigned_pair, unsigned_pair, magnitude_abs, magnitude_abs]
  exact ⟨SignedWords.minimum32, SignedWords.minimum64, BitVec.abs_intMin, BitVec.abs_intMin⟩

/-- Move the negative half below the nonnegative half. -/
def key (x : BitVec w) := x + BitVec.intMin w

theorem unsigned_key (x : BitVec (w+1)) :
    ((key x).toNat : Int) = x.toInt + ((2^w : Nat) : Int) := by
  have hx := x.isLt
  rw [key, BitVec.toNat_add, BitVec.toNat_intMin_of_pos (by omega),
    BitVec.toInt_eq_toNat_cond, Nat.add_sub_cancel, Nat.pow_succ]
  rw [Nat.pow_succ] at hx
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem order (x y : BitVec (w+1)) : (key x).ult (key y) = x.slt y := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.ult_iff_toNat_lt, BitVec.slt_iff_toInt_lt]
  have hx := unsigned_key x
  have hy := unsigned_key y
  omega

theorem extrema (x y : BitVec w) (order : (key x).ult (key y) = x.slt y) :
    (if (key x).ult (key y) then x else y).toInt = min x.toInt y.toInt ∧
    (if (key x).ult (key y) then y else x).toInt = max x.toInt y.toInt := by
  rw [order]
  simp only [BitVec.slt_iff_toInt_lt]
  split <;> omega

def right (x : BitVec w) (k : Nat) :=
  if x.msb then ~~~((~~~x) >>> (k % w)) else x >>> (k % w)

theorem signed_shift (x : BitVec w) (k : Nat) :
    right x k = x.sshiftRight (k % w) := by
  unfold right
  split
  · next h => exact (BitVec.sshiftRight_eq_of_msb_true h).symm
  · next h => exact (BitVec.sshiftRight_eq_of_msb_false (by simpa using h)).symm

theorem masks (k : Nat) :
    ((k % 2^32) &&& 31) = k % 32 ∧ ((k % 2^32) &&& 63) = k % 64 := by
  rw [show 31 = 2^5 - 1 by decide, show 63 = 2^6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  exact SignedWords.low_count k

def extend (x : BitVec 32) : BitVec 64 :=
  if x.msb then ~~~((~~~x).setWidth 64) else x.setWidth 64

theorem widening (x : BitVec 32) : extend x = x.signExtend 64 := by
  unfold extend
  split
  · next h => exact (BitVec.signExtend_eq_not_setWidth_not_of_msb_true h).symm
  · next h => exact (BitVec.signExtend_eq_setWidth_of_msb_false (by simpa using h)).symm

theorem observe_extension (x : BitVec 32) :
    (extend x).toInt = x.toInt ∧ (extend x).setWidth 32 = x ∧
    (x.setWidth 64).toNat = x.toNat := by
  rw [widening]
  refine ⟨SignedWords.widen x, SignedWords.wide_roundtrip x, ?_⟩
  have h := x.isLt
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

theorem planes (x : BitVec 64) :
    ((x.extractLsb' 32 32) ++ (x.setWidth 32)) = x := by
  bv_decide

/-- An unsigned reducer adds complete words. Signs are read after the join. -/
def total (xs : List (BitVec w)) := xs.foldl (· + ·) 0

theorem permute (xs ys : List (BitVec w)) (h : xs.Perm ys) :
    ∀ init, xs.foldl (· + ·) init = ys.foldl (· + ·) init := by
  induction h with
  | nil => intro; rfl
  | cons _ _ ih => intro; exact ih _
  | swap a b rest =>
    intro init
    simp only [List.foldl_cons, BitVec.add_assoc, BitVec.add_comm b a]
  | trans _ _ ih jh => intro init; exact (ih init).trans (jh init)

theorem reduce (xs ys lanes : List (BitVec w)) (padding : Nat)
    (h : lanes.Perm (xs ++ ys)) :
    ((total xs + total ys) + total (List.replicate padding 0 : List (BitVec w))).toInt =
      (total lanes).toInt := by
  have pad : total (List.replicate padding 0 : List (BitVec w)) = 0 := by
    induction padding with
    | zero => rfl
    | succ n ih => simpa [total, List.replicate_succ] using ih
  unfold total at *
  rw [pad, permute _ _ h, SignedWords.combine]
  simp

#print axioms magnitude_agrees
#print axioms magnitude_abs
#print axioms divisor_nonzero
#print axioms output_sign
#print axioms unsigned_pair
#print axioms quotient_remainder
#print axioms failure
#print axioms minimum_words
#print axioms unsigned_key
#print axioms order
#print axioms extrema
#print axioms signed_shift
#print axioms masks
#print axioms widening
#print axioms observe_extension
#print axioms planes
#print axioms permute
#print axioms reduce

end Sator.SignedGpu
