import Kernel

/-! Contiguous map and reduction lowering. Worker intervals run in parallel,
    every chunk is local, results are reassembled in order. -/
namespace Sator.KernelNative
open Kernel

theorem split_range (start left right : Nat) :
    List.range' start (left + right) =
    List.range' start left ++ List.range' (start + left) right := by
  induction left generalizing start with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, List.range'_succ, List.range'_succ]
    simp only [List.cons_append, ih]
    rw [show start+1+n = start+n.succ by omega]

theorem indices (start n width : Nat) (h : 0 < width) (has : 0 < n) :
    min width n + (n - min width n) = n ∧
    n - min width n < n ∧
    List.range' start n = List.range' start (min width n) ++
      List.range' (start + min width n) (n - min width n) := by
  have e : min width n + (n - min width n) = n := by omega
  refine ⟨e, by omega, ?_⟩
  exact (congrArg (List.range' start) e.symm).trans (split_range _ _ _)

theorem local_bound {base length i count : Nat} (h : base + length ≤ count)
    (localIndex : i < length) (fit : count < 2^32) :
    base + i < count ∧ base + i < 2^32 := by omega

theorem distinct {a b n i j : Nat} (order : a+n ≤ b) (low : i < n) :
    a+i ≠ b+j := by omega

theorem canceled_partial {α : Type} (xs : List (List α)) (f : α → Word)
    (base : Word) : (xs.map (total f)).foldl (· + ·) base =
      xs.flatten.foldl (fun a x => a + f x) base := by
  exact (accumulate id _ base).trans
    ((congrArg (base + ·) (sum_chunks f xs)).trans (accumulate f xs.flatten base).symm)

theorem masked_count (n : Word) : (n &&& 31).toNat = n.toNat % 32 := by
  rw [BitVec.toNat_and, show (31 : Word).toNat = 2^5 - 1 by decide]
  exact Nat.and_two_pow_sub_one_eq_mod ..

#print axioms indices
#print axioms local_bound
#print axioms distinct
#print axioms canceled_partial
#print axioms masked_count
end Sator.KernelNative
