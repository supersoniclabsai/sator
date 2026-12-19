import FloatPtx

/-! Check register operations for all operands, separately from a verdict
    on one invocation. Both machines use the same Soft64 arithmetic. -/
namespace Sator.FloatSource.Gpu
open Binary64

def evalOpcode (op : Nat) (x y z : Bits) := (decodeOp op).bind (Alu.eval x y z)

private theorem bool_eq (b : Bool) : some (flag b) = some (raw (Machine.flag b)) := by
  cases b <;> rfl

theorem doubles (a b junk : Bits) (op : Nat)
    (valid : op ∈ [0x61,0x62,0x63,0x64,0x65,0x66,0xa0,0xa1,0xa2,0xa3]) :
    evalOpcode op a b junk = (Machine.binary op (.double a) (.double b)).map raw := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact bool_eq _

theorem wide (a b junk : Bits) (op : Nat) (valid : op ∈ [0x84,0x86,0x88]) :
    evalOpcode op a b junk = (Machine.binary op (.wide a) (.wide b)).map raw := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl|rfl|rfl <;> rfl

private theorem small (a : Word) : (a.setWidth 64).setWidth 32 = a := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]

private theorem same (a b : Word) : (a.setWidth 64 == b.setWidth 64) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => by rw [← small a, ← small b, h], fun h => by rw [h]⟩

theorem predicates (a b : Word) (junk : Bits) (op : Nat)
    (valid : op ∈ [0x46,0x47,0x49,0x4b,0x4d,0x4f]) :
    evalOpcode op (a.setWidth 64) (b.setWidth 64) junk =
      (Machine.binary op (.word a) (.word b)).map raw := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [evalOpcode,decodeOp,Option.bind_some,Alu.eval,Machine.binary,Option.map_some,
      bne, same, gt_iff_lt, ge_iff_le, BitVec.setWidth_lt_setWidth_iff_of_le (by decide : 32 ≤ 64),
      BitVec.setWidth_le_setWidth_iff_of_le (by decide : 32 ≤ 64)] <;> exact bool_eq _

theorem words (a b : Word) (junk : Bits) (op : Nat)
    (valid : op ∈ [0x6a,0x6b,0x6c,0x6e,0x70,0x71,0x72,0x73]) :
    evalOpcode op (a.setWidth 64) (b.setWidth 64) junk =
      (Machine.binary op (.word a) (.word b)).map raw := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [evalOpcode,decodeOp,Option.bind_some,Alu.eval,Machine.binary,Option.map_some,raw,small]
  all_goals split <;> rfl

theorem choose (a b : Bits) (cond : Word) :
    evalOpcode 0x1b a b (cond.setWidth 64) = some (if cond == 0 then b else a) := by
  change some (if cond.setWidth 64 == (0 : Word).setWidth 64 then b else a) = _
  rw [same]

theorem unary (x y z : Bits) (op : Nat) (valid : op ∈ [0x99,0x9a,0x9f,0xbd,0xfc03]) :
    evalOpcode op x y z = (Machine.unary op (.double x)).map raw := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl|rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · have bound : Soft64.toWord x < 2^32 := by
      unfold Soft64.toWord
      split
      · decide
      · exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide)
    change some (BitVec.ofNat 64 (Soft64.toWord x)) =
      some ((BitVec.ofNat 32 (Soft64.toWord x)).setWidth 64)
    rw [BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) bound]

theorem word_unary (x : Word) (y z : Bits) (op : Nat) (valid : op ∈ [0x45,0xad,0xb8]) :
    evalOpcode op (x.setWidth 64) y z = (Machine.unary op (.word x)).map raw := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl|rfl|rfl
  · change some (flag (x.setWidth 64 == (0 : Word).setWidth 64)) = _
    rw [same]
    exact bool_eq _
  · rfl
  · change some (Soft64.ofWord (x.setWidth 64).toNat) = _
    rw [BitVec.toNat_setWidth_of_le (by decide)]
    rfl

theorem wide_unary (x y z : Bits) (op : Nat) (valid : op ∈ [0xa7,0xbf]) :
    evalOpcode op x y z = (Machine.unary op (.wide x)).map raw := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl|rfl <;> rfl

end Sator.FloatSource.Gpu
