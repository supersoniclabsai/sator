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

/-- PTX word shifts clamp the count. OPERA emits a mask before the shift. -/
def clamped (left : Bool) (x y : Word) : Word :=
  if y.toNat < 32 then (if left then x <<< y.toNat else x >>> y.toNat) else 0

theorem masked_lane (left : Bool) (x y : Word) (z : Bits) :
    Gpu.Alu.eval (x.setWidth 64) (y.setWidth 64) z (alu left) =
      some ((clamped left x (y &&& 31)).setWidth 64) := by
  simp only [(lane left x y z).2, clamped, ite_true, (mask y).1, result,
    Nat.mod_lt _ (by decide : 0 < 32)]

theorem masked_text (d : Nat) (left : Bool) :
    let a := "%s" ++ toString d
    let b := "%s" ++ toString (d+1)
    let name := if left then "shl.b32" else "shr.u32"
    (alu left).line d =
      s!"cvt.u32.u64 %u, {a};\ncvt.u32.u64 %v, {b};\n" ++ "" ++
      "and.b32 %v, %v, 31;\n" ++ s!"{name} %u, %u, %v;\ncvt.u64.u32 {a}, %u;\n" := by
  cases left <;> rfl

/-- Word-level identity behind examples/shifts64, including n > 32.
    This does not quantify over parsing or whole-program execution. -/
theorem rotation (lo hi n : Word) :
    let k := n &&& 31
    ((result true lo n ||| result false lo (32 - n)) ^^^ hi) =
    ((result true lo k ||| result false lo ((32 - k) &&& 31)) ^^^ hi) := by
  have left : (n &&& 31).toNat % 32 = n.toNat % 32 := by
    rw [(mask n).1, Nat.mod_mod]
  have right : (((32 : Word) - (n &&& 31)) &&& 31).toNat % 32 = ((32 : Word) - n).toNat % 32 := by
    rw [(mask _).1, Nat.mod_mod, BitVec.toNat_sub, BitVec.toNat_sub, (mask n).1]
    have h := n.isLt
    have c : (32 : Word).toNat = 32 := rfl
    omega
  simp only [result,left,right,ite_true,Bool.false_eq_true,ite_false]

#print axioms masked_lane
#print axioms masked_text
#print axioms rotation
#print axioms mask
#print axioms rom
#print axioms source
#print axioms wasm
#print axioms lane
#print axioms x86
end Sator.FloatSource.WordShift
