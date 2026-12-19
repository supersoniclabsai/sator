import Kernel
import KernelWide

/-! Format of native word-vector results after a successful kernel call. -/
namespace Sator.KernelOutput
open Sator.KernelWide

def encode64 (x : D) := bytes (lo x) ++ bytes (hi x)

theorem roundtrip32 (x : W) :
    (bytes x).length = 4 ∧ BitVec.ofNat 32 (decode (bytes x)) = x := by
  refine ⟨rfl, ?_⟩
  rw [four_bytes, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem roundtrip64 (x : D) :
    (encode64 x).length = 8 ∧ BitVec.ofNat 64 (decode (encode64 x)) = x := by
  obtain ⟨size, bits⟩ := eight_bytes x
  refine ⟨size, ?_⟩
  rw [encode64, bits, BitVec.ofNat_toNat, BitVec.setWidth_eq]

def rgba (r g b a : Byte) : W :=
  r.setWidth 32 ||| (g.setWidth 32 <<< 8) ||| (b.setWidth 32 <<< 16) |||
    (a.setWidth 32 <<< 24)

theorem channel_order (r g b a : Byte) : bytes (rgba r g b a) = [r, g, b, a] := by
  have packed : rgba r g b a = a ++ (b ++ (g ++ r)) := by
    unfold rgba
    rw [BitVec.or_comm (r.setWidth 32), ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or,
        BitVec.or_comm ((g ++ r).setWidth 32), ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or,
        BitVec.or_comm ((b ++ (g ++ r)).setWidth 32), ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or,
        BitVec.setWidth_eq]
  rw [packed]
  have hr := r.isLt
  have hg := g.isLt
  have hb := b.isLt
  have ha := a.isLt
  simp only [bytes, BitVec.toNat_append_eq_mul_add, List.cons.injEq, and_true]
  repeat' first | constructor | apply BitVec.eq_of_toNat_eq
  all_goals simp only [BitVec.toNat_ofNat]
  all_goals omega

variable {α : Type} {width : Nat}

def stream (ofWord : α → List Byte) (values : List α) := values.flatMap ofWord

theorem length (ofWord : α → List Byte) (size : ∀ x, (ofWord x).length = width)
    (values : List α) :
    (stream ofWord values).length = values.length * width := by
  induction values with
  | nil => simp [stream]
  | cons x xs ih =>
    unfold stream at *
    rw [List.flatMap_cons, List.length_append, size, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem slice {ofWord : α → List Byte} {chunks : List (List α)} {values : List α}
    (complete : chunks.flatten = values) :
    chunks.flatMap (stream ofWord) = stream ofWord values := by
  subst values
  induction chunks with
  | nil => rfl
  | cons xs rest ih =>
    rw [List.flatMap_cons, ih, List.flatten_cons]
    simp only [stream, List.flatMap_append]

theorem ordered_parallel (pixel : Nat → α) (ofWord : α → List Byte) {n : Nat}
    {ranges : List (List Nat)} (cover : ranges.flatten = List.range n) :
    (ranges.map (List.map pixel)).flatMap (stream ofWord) =
      stream ofWord ((List.range n).map pixel) :=
  slice ((Kernel.map_chunks pixel ranges).trans (by rw [cover]))

theorem valid_prefix {count i : Nat} (small : width = 4 ∨ width = 8)
    (cap : count ≤ 32768 / width) (live : i < count) :
    i * width + width ≤ count * width ∧ count * width ≤ 32768 := by
  rcases small with rfl | rfl <;> omega

theorem tail {n : Nat} (small : width = 4 ∨ width = 8) :
    n % (32768 / width) * width < 32768 := by
  rcases small with rfl | rfl <;> omega

#print axioms roundtrip32
#print axioms roundtrip64
#print axioms channel_order
#print axioms length
#print axioms slice
#print axioms ordered_parallel
#print axioms valid_prefix
#print axioms tail
end Sator.KernelOutput
