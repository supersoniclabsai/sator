import FloatElf
import FloatSelect

/-! Universal checks for the encoded SSE2 comparison sequences.
    The parity correction for unordered inputs matters even for equality.
    All statements concern the grouped decoder and Soft64 model. -/
namespace Sator.FloatSource.X64
open Binary64 Soft64

def decodeCompare (x y : Bits) (op : Gpu.Alu) : Option Bits := do
  let code ← Native.arithmetic 0 op
  let .ucomisd reverse cc parity combine ← parsePop code 0 | none
  compareDouble (if reverse then y else x) (if reverse then x else y) cc parity combine

private theorem symmetric (x y : Bits) : equal x y = equal y x := by
  have same : (x == y) = (y == x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact eq_comm
  simp [equal, Bool.or_comm, Bool.and_comm, same]

private theorem above (x y : Bits) :
    compareDouble x y 0x97 0x89 0xf8 = some (Gpu.flag (less y x)) := by
  cases hx : isNaN x <;> cases hy : isNaN y
  · have law := Web.ordered x y hx hy
    cases xy : less x y <;> cases yx : less y x <;> cases eq : equal x y <;>
      simp [xy,yx,eq] at law <;> simp [compareDouble,condition,Gpu.flag,hx,hy,xy,eq]
  all_goals simp [compareDouble,condition,Gpu.flag,hx,hy,less]

private theorem atLeast (x y : Bits) :
    compareDouble x y 0x93 0x89 0xf8 = some (Gpu.flag (less y x || equal x y)) := by
  cases hx : isNaN x <;> cases hy : isNaN y
  · rw [symmetric x y, Web.ordered y x hy hx]
    cases xy : less x y <;> simp [compareDouble,condition,Gpu.flag,hx,hy,xy]
  all_goals simp [compareDouble,condition,Gpu.flag,hx,hy,less,equal]

theorem comparisons (x y z : Bits) (op : Gpu.Alu)
    (valid : op ∈ [.feq,.fne,.flt,.fgt,.fle,.fge]) :
    decodeCompare x y op = Gpu.Alu.eval x y z op := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl|rfl|rfl|rfl|rfl|rfl
  · change compareDouble x y 0x94 0x9b 0x20 = some (Gpu.flag (equal x y))
    cases hx : isNaN x <;> cases hy : isNaN y <;>
      simp [compareDouble,condition,Gpu.flag,hx,hy,equal]
  · change compareDouble x y 0x95 0x9a 8 = some (Gpu.flag (!equal x y))
    cases hx : isNaN x <;> cases hy : isNaN y <;>
      simp [compareDouble,condition,Gpu.flag,hx,hy,equal]
  · exact above y x
  · exact above x y
  · change compareDouble y x 0x93 0x89 0xf8 = some (Gpu.flag (less x y || equal x y))
    rw [symmetric x y]
    exact atLeast y x
  · exact atLeast x y

theorem arithmetic (x y z : Bits) (op : Gpu.Alu)
    (valid : op ∈ [.fadd,.fsub,.fmul,.fdiv]) :
    ((Native.arithmetic 0 op).bind fun code =>
      (parsePop code 0).bind fun g => match g with
      | .binary b => binary x y b
      | _ => none) = Gpu.Alu.eval x y z op := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl|rfl|rfl|rfl <;> rfl

#print axioms comparisons
#print axioms arithmetic
end Sator.FloatSource.X64
