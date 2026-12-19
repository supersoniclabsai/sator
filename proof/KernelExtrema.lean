import Std

/-! Model scalar comparison separately from the bits of the chosen operand.
    A missing key is unordered with every key, including itself. -/
namespace Sator.KernelExtrema

def key {width : Nat} (infinity : Nat) (word : BitVec width) : Option Int :=
  let magnitude := word.toNat % 2^(width - 1)
  if magnitude > infinity then none
  else some (if word.msb then -(Int.ofNat magnitude) else Int.ofNat magnitude)

abbrev key32 (x : BitVec 32) := key 0x7f800000 x
abbrev key64 (x : BitVec 64) := key 0x7ff0000000000000 x

def ordered (cmp : Int → Int → Bool) : Option Int → Option Int → Bool
  | some x, some y => cmp x y
  | _, _ => false

def original (cmp : Int → Int → Bool) (x y : Option Int) (a b : α) :=
  if x.isNone then b else if y.isNone || ordered cmp x y then a else b

def strict (cmp : Int → Int → Bool) (x y : Option Int) (a b : α) :=
  if x.isNone || ordered cmp x y then b else a

theorem minimum (x y : Option Int) (a b : α) :
    original (fun u v => decide (u ≤ v)) x y a b =
    strict (fun u v => decide (u > v)) x y a b := by
  cases x <;> cases y <;> simp [original, strict, ordered]
  split <;> split <;> first | rfl | omega

theorem maximum (x y : Option Int) (a b : α) :
    original (fun u v => decide (u ≥ v)) x y a b =
    strict (fun u v => decide (u < v)) x y a b := by
  cases x <;> cases y <;> simp [original, strict, ordered]
  split <;> split <;> first | rfl | omega

/-- Equality here compares the full payload, including zero signs and NaN bits. -/
theorem bitwise {width : Nat} (classify : BitVec width → Option Int)
    (a b : BitVec width) :
    let x := classify a
    let y := classify b
    original (fun u v => decide (u ≤ v)) x y a b =
      strict (fun u v => decide (u > v)) x y a b ∧
    original (fun u v => decide (u ≥ v)) x y a b =
      strict (fun u v => decide (u < v)) x y a b :=
  ⟨minimum _ _ _ _, maximum _ _ _ _⟩

theorem special :
    key32 0 = key32 0x80000000 ∧ key64 0 = key64 0x8000000000000000 ∧
    key32 0x80000001 = some (-1) ∧ key64 1 = some 1 ∧
    key32 0x7f800000 = some 0x7f800000 ∧ key64 0xfff0000000000000 = some (-0x7ff0000000000000) ∧
    key32 0xff800001 = none ∧ key64 0x7ff8000000000001 = none := by decide

end Sator.KernelExtrema

#print axioms Sator.KernelExtrema.minimum
#print axioms Sator.KernelExtrema.maximum
#print axioms Sator.KernelExtrema.bitwise
#print axioms Sator.KernelExtrema.special
