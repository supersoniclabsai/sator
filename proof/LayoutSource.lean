import Core

/-! File and type checks used by the scalar cell writer. The scalar reader
    and the correspondence between native bytes and MIR remain assumptions. -/
namespace Sator.LayoutSource
open Core

def opcode : Op → Nat
  | .add => 3 | .sub => 4 | .mul => 5
  | .band => 6 | .bor => 7 | .bxor => 8
  | .eq => 9 | .ne => 10 | .lt => 11
  | .le => 12 | .gt => 13 | .ge => 14

def kind : Ty → Nat
  | .word => 0
  | .bit => 1

def result : Option Ty → Nat
  | some t => kind t
  | none => 2

def binary (tag a b : Nat) : Nat :=
  if tag < 3 ∨ tag > 14 ∨ a ≠ b ∨ (a = 1 ∧ (tag ≤ 5 ∨ tag > 10)) then 2
  else if tag > 8 then 1 else a

theorem binary_kind (op : Op) (a b : Ty) :
    binary (opcode op) (kind a) (kind b) =
      result (if b = a then op.result a else none) := by
  cases op <;> cases a <;> cases b <;> decide

theorem invalid_opcode {tag : Nat} (bad : tag < 3 ∨ 14 < tag) (a b : Nat) :
    binary tag a b = 2 := by
  unfold binary
  split
  · rfl
  · omega

def selectKind (c a b : Nat) : Nat :=
  if c = 1 ∧ a = b then a else 2

theorem select_kind (c a b : Ty) :
    selectKind (kind c) (kind a) (kind b) =
      result (if c = .bit ∧ a = b then some a else none) := by
  cases c <;> cases a <;> cases b <;> decide

theorem request {n label : Nat} (entry : label = 6 ∨ label = 5)
    (small : n ≤ 131071 - label) :
    1 + label + n ≤ 131072 ∧ 2 * (1 + label + n) + 8 < 2 ^ 32 := by
  omega

theorem record {n label i : Nat} (entry : label = 6 ∨ label = 5)
    (small : n ≤ 1006) (live : i < n) :
    7 + label + 4 * i + 3 < 7 + label + 4 * n ∧
    7 + label + 4 * n < 2 ^ 32 ∧ i + 2 ≤ 1007 := by
  omega

-- Each preceding value has a name of at most five bytes, including 'v'.
-- An operand is a ten-digit constant with a four-byte prefix, a binary
-- expression or a three-wire selection. The selection is the longest.
theorem line_bounds {wire digits : Nat} (short : wire ≤ 5) (decimal : digits ≤ 10) :
    4 + digits ≤ 21 ∧ wire + 4 + wire ≤ 21 ∧
    wire + 3 + wire + 3 + wire ≤ 21 ∧
    (7 + 7 + wire + 2) + (9 + wire + 3 + 21 + 2) ≤ 80 := by
  omega

-- A header with six name letters, two input ports and one output port.
-- The trailer references one wire, then terminates the module.
theorem fixed_bounds : (18 + 2 * 24 + 28 + 3) + (15 + 5 + 2 + 10) < 256 := by
  decide

theorem capacity {fixed records count : Nat} (small : count ≤ 1006)
    (ports : fixed < 256) (lines : records ≤ count * 80) :
    fixed + records < 256 + 80 * count ∧ 256 + 80 * count < 2 ^ 32 := by
  omega

theorem decimal_step {value place : Nat} (word : value < 2 ^ 32)
    (positive : 0 < place) (more : 10 ≤ value / place) :
    0 < place * 10 ∧ place * 10 < 2 ^ 32 := by
  have h := (Nat.le_div_iff_mul_le positive).mp more
  omega

end Sator.LayoutSource
