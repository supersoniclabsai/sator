import ArithmeticMasks

/-! Scoped mask proofs for symbolic validation. The verifier reconstructs
    the bound from each expression with no annotation from the optimizer.
    A rewrite still needs a proof of its concrete side condition. -/
namespace Sator.ArithmeticRewrite
open Core Inference

/-- Every instance contains its own soundness proof. Missing information
    falls back to all ones. No global proof-search rule is installed. -/
class Known (x : W) (a : outParam W) : Prop where
  fits : Fits x a

scoped instance (priority := low) defaultMask (x : W) : Known x unknown where
  fits := input x

-- The simplifier reduces word literals to this normal form.
scoped instance literalMask (n : Nat) : Known (BitVec.ofNat 32 n) (BitVec.ofNat 32 n) where
  fits := literal _

section Possible
variable {x y a b : W} [hx : Known x a] [hy : Known y b]
scoped instance : Known (x &&& y) (a &&& b) where
  fits := (bitwise hx.fits hy.fits).1
scoped instance : Known (x ||| y) (a ||| b) where
  fits := (bitwise hx.fits hy.fits).2.1
scoped instance : Known (x ^^^ y) (a ||| b) where
  fits := (bitwise hx.fits hy.fits).2.2
scoped instance (p : Prop) [Decidable p] : Known (if p then x else y) (a ||| b) where
  fits := by
    by_cases h : p
    · simpa [h] using Inference.select 1 hx.fits hy.fits
    · simpa [h] using Inference.select 0 hx.fits hy.fits

scoped instance : Known (x + y) (ArithmeticMasks.add a b) where
  fits := ArithmeticMasks.addition hx.fits hy.fits
scoped instance : Known (x - y) (ArithmeticMasks.sub a b) where
  fits := ArithmeticMasks.subtraction hx.fits hy.fits

def product (a b : W) :=
  if b = BitVec.twoPow 32 b.ctz.toNat then a <<< b.ctz.toNat
  else if a = BitVec.twoPow 32 a.ctz.toNat then b <<< a.ctz.toNat
  else ArithmeticMasks.mul a b

scoped instance : Known (x * y) (product a b) where
  fits := by
    unfold product
    split
    · next eq => exact ArithmeticMasks.scale hx.fits (eq ▸ hy.fits)
    · split
      · next eq => exact ArithmeticMasks.scale_left (eq ▸ hx.fits) hy.fits
      · exact ArithmeticMasks.multiplication hx.fits hy.fits

theorem mask (m : W) (ok : a &&& m = a) : x &&& m = x := widen hx.fits ok

theorem mask_zero (ok : a &&& b = 0) : x &&& y = 0 := disjoint hx.fits hy.fits ok

theorem or_covered (m : W) (ok : a &&& m = a) : x ||| m = m := by
  have h := mask (x := x) m ok
  rw [← h]
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and]
  cases m[i] <;> simp

theorem or_covering (m : W) (ok : a &&& m = a) : m ||| x = m := by
  rw [BitVec.or_comm]
  exact or_covered m ok

theorem or_left (y m : W) (ok : a &&& m = 0) : (x ||| y) &&& m = y &&& m :=
  (discard hx.fits y m ok).1
theorem or_right (y m : W) (ok : a &&& m = 0) : (y ||| x) &&& m = y &&& m :=
  (discard hx.fits y m ok).2.1
theorem xor_left (y m : W) (ok : a &&& m = 0) : (x ^^^ y) &&& m = y &&& m :=
  (discard hx.fits y m ok).2.2.1
theorem xor_right (y m : W) (ok : a &&& m = 0) : (y ^^^ x) &&& m = y &&& m :=
  (discard hx.fits y m ok).2.2.2

end Possible

/-- A required bit of a word gives a lower bound. The default is zero
    even for a parameter with a narrower source type. -/
class Required (x : W) (a : outParam W) : Prop where
  fits : Fits a x

scoped instance (priority := low) defaultRequired (x : W) : Required x 0 where
  fits := by simp [Fits]

scoped instance literalRequired (n : Nat) :
    Required (BitVec.ofNat 32 n) (BitVec.ofNat 32 n) where
  fits := literal _

scoped instance orRequired {x y a b : W} [hx : Required x a] [hy : Required y b] :
    Required (x ||| y) (a ||| b) where
  fits := (bitwise hx.fits hy.fits).2.1

section Comparisons
variable {x y a b : W} [hx : Known x a] [hy : Required y b]

theorem lt_right (ok : a < b) : x < y :=
  BitVec.lt_def.mpr (Nat.lt_of_le_of_lt (BitVec.le_def.mp (bounds hx.fits))
    (Nat.lt_of_lt_of_le (BitVec.lt_def.mp ok) (BitVec.le_def.mp (bounds hy.fits))))

theorem le_right (ok : a ≤ b) : x ≤ y :=
  BitVec.le_def.mpr (Nat.le_trans (BitVec.le_def.mp (bounds hx.fits))
    (Nat.le_trans (BitVec.le_def.mp ok) (BitVec.le_def.mp (bounds hy.fits))))

theorem ne_right (ok : b &&& a ≠ b) : x ≠ y :=
  fun eq => ok (widen hy.fits (eq ▸ hx.fits))

theorem ne_left (ok : b &&& a ≠ b) : y ≠ x := Ne.symm (ne_right ok)

theorem not_lt_left (ok : a ≤ b) : ¬ y < x := by
  have h := BitVec.le_def.mp (le_right (x := x) (y := y) ok)
  rw [BitVec.lt_def]
  omega

theorem not_le_left (ok : a < b) : ¬ y ≤ x := by
  have h := BitVec.lt_def.mp (lt_right (x := x) (y := y) ok)
  rw [BitVec.le_def]
  omega

/-- Ordered folds preserve the actual result words for all four ways
    to spell either decision. All results are canonical Bool values. -/
theorem strict_results (ok : a < b) :
    Op.lt.eval x y = 1 ∧ Op.gt.eval y x = 1 ∧
    Op.ge.eval x y = 0 ∧ Op.le.eval y x = 0 := by
  have h := lt_right (x := x) (y := y) ok
  have n := not_le_left (x := x) (y := y) ok
  simp [Op.eval, bit, h, n]

theorem inclusive_results (ok : a ≤ b) :
    Op.le.eval x y = 1 ∧ Op.ge.eval y x = 1 ∧
    Op.gt.eval x y = 0 ∧ Op.lt.eval y x = 0 := by
  have h := le_right (x := x) (y := y) ok
  have n := not_lt_left (x := x) (y := y) ok
  simp [Op.eval, bit, h, n]

theorem different_results (ok : b &&& a ≠ b) :
    Op.eq.eval x y = 0 ∧ Op.eq.eval y x = 0 ∧
    Op.ne.eval x y = 1 ∧ Op.ne.eval y x = 1 := by
  have h := ne_right (x := x) (y := y) ok
  simp [Op.eval, bit, h, Ne.symm h]

end Comparisons

#print axioms mask
#print axioms mask_zero
#print axioms or_covered
#print axioms or_covering
#print axioms or_left
#print axioms or_right
#print axioms xor_left
#print axioms xor_right
#print axioms lt_right
#print axioms le_right
#print axioms ne_right
#print axioms ne_left
#print axioms not_lt_left
#print axioms not_le_left
#print axioms orRequired
#print axioms strict_results
#print axioms inclusive_results
#print axioms different_results
end Sator.ArithmeticRewrite
