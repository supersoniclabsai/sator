import Soft64
import Tensor64

/-! Instantiate tensor scheduling with a concrete integer reference.
    Intermediate NaN payloads need only be normalized at output. -/
namespace Sator.Soft64Tensor
open Binary64 Tensor64

def relu (x : Bits) := if isNaN x || Soft64.less 0 x then x else 0

def arithmetic : Engine where
  zero := 0
  add := Soft64.add
  sub := Soft64.sub
  mul := Soft64.mul
  relu := relu

def reference : Engine where
  zero := 0
  add x y := observe (Soft64.add x y)
  sub x y := observe (Soft64.sub x y)
  mul x y := observe (Soft64.mul x y)
  relu x := observe (relu x)

theorem neg_nan (x : Bits) : isNaN (Soft64.neg x) = isNaN x := by
  simp only [isNaN, Soft64.neg, BitVec.extractLsb'_xor,
    show (0x8000000000000000 : Bits).extractLsb' 52 11 = 0#11 by decide,
    show (0x8000000000000000 : Bits).extractLsb' 0 52 = 0#52 by decide, BitVec.xor_zero]

theorem respects_nan (f : Bits → Bits → Bits)
    (left : ∀ x y, isNaN x → f x y = canonical)
    (right : ∀ x y, isNaN y → f x y = canonical) (x y : Bits) :
    f x y = f (observe x) (observe y) := by
  have nan : isNaN canonical = true := by decide
  by_cases a : isNaN x
  · simp only [observe, a, ↓reduceIte]
    rw [left _ _ a, left _ _ nan]
  by_cases b : isNaN y
  · simp only [observe, b, ↓reduceIte]
    rw [right _ _ b, right _ _ nan]
  simp [observe, a, b]

theorem strict : Strict reference arithmetic := by
  constructor
  · decide
  · intro x y
    exact congrArg observe (respects_nan Soft64.add
      (by intro a b h; simp [Soft64.add,h]) (by intro a b h; simp [Soft64.add,h]) x y)
  · intro x y
    exact congrArg observe (respects_nan Soft64.sub
      (by intro a b h; simp [Soft64.sub,Soft64.add,h])
      (by intro a b h; simp [Soft64.sub,Soft64.add,neg_nan,h]) x y)
  · intro x y
    exact congrArg observe (respects_nan Soft64.mul
      (by intro a b h; simp [Soft64.mul,h]) (by intro a b h; simp [Soft64.mul,h]) x y)
  · intro x
    change observe (relu x) = observe (relu (observe x))
    by_cases a : isNaN x
    · have nan : isNaN canonical = true := by decide
      simp [observe,relu,a,nan]
    · rw [show observe x = x from ite_eq_right a]

theorem schedules (s : Tensor.Shape) (env : Nat → Grid) (x : TensorBytes.Expr) :
    run s true arithmetic env x = run s false arithmetic env x :=
  outputs_equal strict strict s true false env x

end Sator.Soft64Tensor

#print axioms Sator.Soft64Tensor.schedules
