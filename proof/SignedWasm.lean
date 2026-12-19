import SignedWords
import WasmBytes

/-! Instruction-level obligations for pure signed scalar kernels.
    A missing result denotes an integer trap. Operands have already been
    evaluated in the current activation. No claim about host execution. -/
namespace Sator.SignedWasm

variable {w : Nat}

/-- Wasm div_s has two exceptional cases. The quotient truncates toward zero. -/
def divS (x y : BitVec w) : Option (BitVec w) :=
  if y = 0 ∨ (x = .intMin w ∧ y = -1) then none
  else some (.ofInt w (x.toInt.tdiv y.toInt))

/-- Wasm rem_s has only the zero-divisor trap. -/
def remS (x y : BitVec w) : Option (BitVec w) :=
  if y = 0 then none else some (.ofInt w (x.toInt.tmod y.toInt))

def quotient (x y : BitVec w) : Option (BitVec w) :=
  if y = -1 then some (0 - x) else divS x y

theorem minus_one (hw : 0 < w) (x : BitVec w) :
    0 - x = x.sdiv (-1) := by
  apply BitVec.toInt_inj.mp
  change (0#w - x).toInt = (x.sdiv (-1#w)).toInt
  rw [BitVec.zero_sub, BitVec.toInt_neg, BitVec.toInt_sdiv, BitVec.neg_one_eq_allOnes,
      BitVec.toInt_allOnes, ite_eq_left hw, Int.tdiv_neg, Int.tdiv_one]

theorem guarded (hw : 0 < w) (x y : BitVec w) :
    quotient x y = if y = 0 then none else some (x.sdiv y) := by
  by_cases h : y = -1
  · subst y
    have nz : (-1 : BitVec w) ≠ 0 := mt BitVec.neg_one_eq_zero_iff.mp (by omega)
    rw [quotient, ite_eq_left rfl, ite_eq_right nz, minus_one hw]
  · rw [quotient, ite_eq_right h, divS]
    by_cases hz : y = 0
    · simp [hz]
    · simp only [hz, h, and_false, or_self, ite_false]
      rw [← BitVec.toInt_sdiv_of_ne_or_ne x y (.inr h), BitVec.ofInt_toInt]

theorem remainder (x y : BitVec w) :
    remS x y = if y = 0 then none else some (x.srem y) := by
  unfold remS
  rw [← BitVec.toInt_srem, BitVec.ofInt_toInt]

theorem agreement (hw : 0 < w) (x y : BitVec w) :
    (do let q ← quotient x y
        let r ← remS x y
        pure (q, r)) = SignedWords.divide x y := by
  rw [guarded hw, remainder, SignedWords.divide]
  split <;> rfl

theorem zero (hw : 0 < w) (x : BitVec w) :
    quotient x 0 = none ∧ remS x 0 = none := by
  simp [guarded hw, remS]

theorem overflow :
    divS (.intMin w) (-1) = none ∧ quotient (.intMin w) (-1) = some (.intMin w) := by
  simp [divS, quotient, BitVec.neg_intMin]

theorem complement (x : BitVec w) : x ^^^ (-1) = ~~~x := by
  change x ^^^ (-1#w) = ~~~x
  rw [BitVec.neg_one_eq_allOnes, BitVec.xor_allOnes]

theorem absolute (x : BitVec w) :
    (if x.slt 0 then 0 - x else x) = SignedWords.magnitude x := by
  simp [SignedWords.magnitude]

theorem minimum (x y : BitVec w) :
    (if x.sle y then x else y).toInt = min x.toInt y.toInt := by
  simp [apply_ite BitVec.toInt, BitVec.sle_iff_toInt_le, Int.min_def]

theorem maximum (x y : BitVec w) :
    (if y.sle x then x else y).toInt = max x.toInt y.toInt := by
  rw [Int.max_comm, Int.max_def]
  simp [apply_ite BitVec.toInt, BitVec.sle_iff_toInt_le]

/-- Equal-width conversion is the identity. Widening uses the source sign. -/
theorem widening (x : BitVec 32) :
    (x.signExtend 64).toInt = x.toInt ∧ (x.setWidth 64).toNat = x.toNat :=
  ⟨SignedWords.widen x, BitVec.toNat_setWidth_of_le (by decide)⟩

theorem narrowing (x : BitVec 64) : (x.setWidth 32).toNat = x.toNat % 2^32 :=
  SignedWords.low_bits x

/-- The same distance conversion works for shl, shr_s and shr_u. -/
theorem distance {n : Nat} (width : w = 32 ∨ w = 64) (k : BitVec n) :
    (k.setWidth w).toNat % w = k.toNat % w := by
  rw [BitVec.toNat_setWidth]
  apply Nat.mod_mod_of_dvd
  rcases width with rfl | rfl <;> decide

theorem shift {n : Nat} (width : w = 32 ∨ w = 64) (x : BitVec w) (k : BitVec n) :
    (x.sshiftRight ((k.setWidth w).toNat % w)).toInt = x.toInt >>> (k.toNat % w) := by
  rw [distance width, SignedWords.arithmetic_shift]

open WasmBytes

theorem signed_digits (k : Nat) (n : Int) :
    Octets (scode k n) ∧ (scode k n).length ≤ k + 1 := by
  induction k generalizing n with
  | zero => simp [scode, Octets]; omega
  | succ k ih =>
    rw [scode]
    split
    · simp [Octets]; omega
    · rw [cons_octets, List.length_cons]
      exact ⟨⟨by omega, (ih _).1⟩, Nat.succ_le_succ (ih _).2⟩

/-- Nine continuation digits leave at most a single signed bit. -/
theorem last_digit (x : BitVec 64) :
    sfinal 9 x.toInt = 0 ∨ sfinal 9 x.toInt = -1 := by
  have lo : -(2^63) ≤ x.toInt := BitVec.le_toInt x
  have hi : x.toInt < 2^63 := BitVec.toInt_lt
  simp only [sfinal]
  omega

theorem constant (x : BitVec 64) (tail : Data) :
    Octets (scode 9 x.toInt) ∧ (scode 9 x.toInt).length ≤ 10 ∧
    readS (scode 9 x.toInt ++ tail) = some (x.toInt, tail) := by
  obtain ⟨bytes, size⟩ := signed_digits 9 x.toInt
  refine ⟨bytes, size, scode_inverse _ _ _ ?_⟩
  have := last_digit x
  unfold Wasm.signedDone
  omega

#print axioms agreement
#print axioms shift
#print axioms constant

end Sator.SignedWasm
