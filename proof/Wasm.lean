import Target

namespace Sator.Wasm
open Core

/-- Op codes in the integer grammar of the WebAssembly binary format. -/
def opcode : Op → Nat
  | .eq => 0x46 | .ne => 0x47 | .lt => 0x49 | .gt => 0x4b | .le => 0x4d | .ge => 0x4f
  | .add => 0x6a | .sub => 0x6b | .mul => 0x6c | .band => 0x71 | .bor => 0x72 | .bxor => 0x73

def operation : Nat → Option Op
  | 0x46 => some .eq | 0x47 => some .ne | 0x49 => some .lt
  | 0x4b => some .gt | 0x4d => some .le | 0x4f => some .ge
  | 0x6a => some .add | 0x6b => some .sub | 0x6c => some .mul
  | 0x71 => some .band | 0x72 => some .bor | 0x73 => some .bxor
  | _ => none

theorem opcode_ok (op : Op) : operation (opcode op) = some op := by cases op <;> rfl

def signedDone (n : Int) : Prop := -64 ≤ n ∧ n < 64

theorem slast (n : Int) (h : signedDone n) :
    (if n % 128 ≥ 64 then n % 128 - 128 else n % 128) = n := by
  unfold signedDone at h
  split <;> omega

theorem cont (n : Int) : n % 128 + 128 * (n / 128) = n ∧ 0 ≤ n % 128 ∧ n % 128 < 128 := by
  omega

theorem sfits (n : Int) (lo : -(2^31) ≤ n) (hi : n < 2^31) :
    signedDone (n / 128 / 128 / 128 / 128) := by unfold signedDone; omega

theorem ufits (n : Nat) (hi : n < 2^32) :
    n / 128 / 128 / 128 / 128 < 128 := by omega

#print axioms slast
#print axioms sfits
#print axioms opcode_ok
end Sator.Wasm
