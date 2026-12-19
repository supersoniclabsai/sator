import Core

/-! Possible-one masks for the scalar interaction schedule.
    Inputs are unrestricted and the equations hold for arbitrary words. -/
namespace Sator.Inference
open Core

def Fits (x mask : W) := x &&& mask = x

def unknown : W := BitVec.allOnes 32

theorem input (x : W) : Fits x unknown := BitVec.and_allOnes
theorem literal (x : W) : Fits x x := by simp [Fits]

theorem widen {x a b : W} (h : Fits x a) (ab : Fits a b) : Fits x b := by
  exact (congrArg (fun w => w &&& b) h.symm).trans
    ((BitVec.and_assoc x a b).trans ((congrArg (fun w => x &&& w) ab).trans h))

theorem bitwise {x y a b : W} (hx : Fits x a) (hy : Fits y b) :
    Fits (x &&& y) (a &&& b) ∧ Fits (x ||| y) (a ||| b) ∧ Fits (x ^^^ y) (a ||| b) := by
  have f (i : Nat) (hi : i < 32) := congrArg (fun w : W => w[i]) hx
  have g (i : Nat) (hi : i < 32) := congrArg (fun w : W => w[i]) hy
  unfold Fits
  refine ⟨?_, ?_, ?_⟩ <;> ext i hi <;>
    have h := f i hi <;> have k := g i hi <;>
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor] at * <;>
    cases u : x[i] <;> cases v : y[i] <;> simp [u, v] at h k ⊢ <;> simp_all

def infer (a b : W) : Op → W
  | .band => a &&& b
  | .bor | .bxor => a ||| b
  | .add | .sub | .mul => unknown
  | _ => 1

theorem comparison (v : Bool) : Fits (bit v) 1 := by
  cases v <;> simp [Fits, bit]

theorem sound {x y a b : W} (op : Op) (hx : Fits x a) (hy : Fits y b) :
    Fits (op.eval x y) (infer a b op) := by
  obtain ⟨band, bor, bxor⟩ := bitwise hx hy
  cases op <;> first | exact band | exact bor | exact bxor | exact input _ | exact comparison _

theorem select {x y a b : W} (c : W) (hx : Fits x a) (hy : Fits y b) :
    Fits (if c = 1 then x else y) (a ||| b) := by
  split
  · apply widen hx
    unfold Fits
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or]
    cases a[i] <;> simp
  · apply widen hy
    unfold Fits
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or]
    cases b[i] <;> simp

theorem zero {x : W} (h : Fits x 0) : x = 0 := by simpa [Fits] using h.symm

theorem disjoint {x y a b : W} (hx : Fits x a) (hy : Fits y b) (sep : a &&& b = 0) :
    x &&& y = 0 := zero (sep ▸ (bitwise hx hy).1)

theorem bounds {x a : W} (h : Fits x a) : x ≤ a := by
  apply BitVec.le_def.mpr
  calc
    x.toNat = (x &&& a).toNat := congrArg BitVec.toNat h.symm
    _ ≤ a.toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_right

theorem distinct {x a c : W} (h : Fits x a) (missing : c &&& a ≠ c) :
    Op.eq.eval x c = 0 ∧ Op.ne.eval x c = 1 := by
  have ne : x ≠ c := by intro eq; exact missing (eq ▸ h)
  simp [Op.eval, bit, ne]

theorem above {x a c : W} (h : Fits x a) (lt : a < c) :
    Op.lt.eval x c = 1 ∧ Op.le.eval x c = 1 ∧
    Op.gt.eval x c = 0 ∧ Op.ge.eval x c = 0 ∧
    Op.lt.eval c x = 0 ∧ Op.le.eval c x = 0 ∧
    Op.gt.eval c x = 1 ∧ Op.ge.eval c x = 1 := by
  have bound := BitVec.le_def.mp (bounds h)
  have larger := BitVec.lt_def.mp lt
  simp [Op.eval, bit, BitVec.lt_def, BitVec.le_def] <;> omega

/-- Dropping one disjoint operand preserves precisely the observed bits.
    Compose this equality per step of the bounded backward walk. -/
theorem discard {x a : W} (h : Fits x a) (y m : W) (sep : a &&& m = 0) :
    (x ||| y) &&& m = y &&& m ∧ (y ||| x) &&& m = y &&& m ∧
    (x ^^^ y) &&& m = y &&& m ∧ (y ^^^ x) &&& m = y &&& m := by
  have z := disjoint h (literal m) sep
  have distribute (u v : W) : (u ^^^ v) &&& m = (u &&& m) ^^^ (v &&& m) := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_xor]
    cases m[i] <;> simp
  simp [BitVec.and_or_distrib_right, distribute, z]

#print axioms input
#print axioms literal
#print axioms widen
#print axioms sound
#print axioms select
#print axioms disjoint
#print axioms distinct
#print axioms above
#print axioms discard
end Sator.Inference
