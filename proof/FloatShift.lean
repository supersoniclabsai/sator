import FloatElf

/-! U32 shifts within the binary64 profile. Compare the source evaluator,
    decoded Wasm, lane ALU, ROM issue and decoded x86 integer group.
    The fixed PTX templates and physical implementations are separate. -/
namespace Sator.FloatSource.WordShift
open Binary64

def code (left : Bool) : Nat := if left then 0x74 else 0x76
def symbol (left : Bool) : String := if left then "<<" else ">>"
def alu (left : Bool) : Gpu.Alu := if left then .shl32 else .shr32
def result (left : Bool) (x y : Word) : Word :=
  if left then x <<< (y.toNat % 32) else x >>> (y.toNat % 32)

theorem mask (y : Word) :
    (y &&& 31).toNat = y.toNat % 32 ∧ (y &&& 31).toNat < 32 := by
  have h : (y &&& 31).toNat = y.toNat % 32 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod y.toNat 5
  exact ⟨h,h ▸ Nat.mod_lt _ (by decide)⟩

theorem source (left : Bool) (x y : Word) :
    wordOp (symbol left) x.toNat y.toNat = some (result left x y).toNat := by
  cases left <;> simp [wordOp,symbol,result,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight]

theorem wasm (left : Bool) (x y : Word) (rest : Machine.Stack) (tail : WasmBytes.Data) :
    Web.opcode 32 (symbol left) = some (code left) ∧
    Machine.instruction (code left) tail = some (.op (code left),tail) ∧
    Machine.operate (code left) (.word y :: .word x :: rest) =
      some (.word (result left x y) :: rest) := by
  cases left <;> exact ⟨rfl,rfl,rfl⟩

private theorem low (x : Word) : (x.setWidth 64).setWidth 32 = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]

theorem lane (left : Bool) (x y : Word) (z : Bits) :
    Gpu.decodeOp (code left) = some (alu left) ∧
    Gpu.Alu.eval (x.setWidth 64) (y.setWidth 64) z (alu left) =
      some ((result left x y).setWidth 64) := by
  cases left <;> refine ⟨rfl,?_⟩ <;> simp only [alu,result,Gpu.Alu.eval,low,ite_true,
    Bool.false_eq_true,ite_false]

def group (pos : Nat) (left : Bool) (x y : Word) : Option Bits := do
  let bytes ← Native.arithmetic pos (alu left)
  let .binary op ← X64.parsePop bytes pos | none
  X64.binary (x.setWidth 64) (y.setWidth 64) op

theorem x86 (pos : Nat) (left : Bool) (x y : Word) :
    group pos left x y = some ((result left x y).setWidth 64) := by
  have count : (y.setWidth 64).toNat = y.toNat := by
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by have := y.isLt; omega)]
  cases left
  · change some ((((x.setWidth 64).setWidth 32) >>> ((y.setWidth 64).toNat % 32)).setWidth 64) = _
    rw [low,count]; rfl
  · change some ((((x.setWidth 64).setWidth 32) <<< ((y.setWidth 64).toNat % 32)).setWidth 64) = _
    rw [low,count]; rfl

theorem rom (left : Bool) (x y : Word) (s : Circuit.State) :
    Circuit.issue ⟨code left,0⟩
      {s with mem := (s.mem.push (x.setWidth 64)).push (y.setWidth 64)} =
      some (.inr {s with pc := s.pc + 1,mem := s.mem.push ((result left x y).setWidth 64)}) := by
  cases left <;> simp [code,result,Circuit.issue,Gpu.decodeOp,Gpu.Alu.arity,guard,
    Array.extract_push,Array.getElem?_push,Gpu.Alu.eval]

#print axioms mask
#print axioms rom
#print axioms source
#print axioms wasm
#print axioms lane
#print axioms x86
end Sator.FloatSource.WordShift
