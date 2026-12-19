import Kernel

/-! Equivalence of a binary recursive U32 range sum and parallel reduction.
    The leaf may observe both endpoints and arbitrary immutable captures.
    All addresses and sums wrap modulo 2^32. -/
namespace Sator.RecursiveSum
open Kernel

abbrev Leaf := Word → Word → Word

def tree (f : Leaf) (base : Word) (n : Nat) : Word :=
  if n ≤ 1 then f base (base + BitVec.ofNat 32 n)
  else tree f base (n/2) +
       tree f (base + BitVec.ofNat 32 (n/2)) (n - n/2)
termination_by n
decreasing_by all_goals omega

def item (f : Leaf) (base : Word) (i : Nat) : Word :=
  let lo := base + BitVec.ofNat 32 i
  f lo (lo + 1)

theorem halves (base stop : Word) :
    let n := (stop - base).toNat
    let mid := base + (stop - base) / 2
    (mid - base).toNat = n / 2 ∧ (stop - mid).toNat = n - n / 2 ∧
      mid = base + BitVec.ofNat 32 (n / 2) ∧ stop = base + BitVec.ofNat 32 n := by
  dsimp only
  generalize h : stop - base = span
  have restore : stop = base + span := by
    subst span
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have half : (span / 2).toNat = span.toNat / 2 := by simp
  have small : span / 2 ≤ span := by
    change (span / 2).toNat ≤ span.toNat
    omega
  rw [restore, show base + span / 2 - base = span / 2 by
        rw [BitVec.add_comm, BitVec.add_sub_cancel],
      show base + span - (base + span / 2) = span - span / 2 by
        rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm base, BitVec.add_comm base, ← BitVec.add_assoc, BitVec.sub_add_cancel],
      BitVec.toNat_sub_of_le small, ← half]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, and_self]

theorem shifted (f : Leaf) (base : Word) (start n : Nat) :
    total (item f base) (List.range' start n) =
    total (item f (base + BitVec.ofNat 32 start)) (List.range' 0 n) := by
  have shift (j : Nat) :
      item f base (start + j) = item f (base + BitVec.ofNat 32 start) j := by
    simp [item, BitVec.ofNat_add, BitVec.add_assoc]
  rw [show List.range' start n = (List.range' 0 n).map (start + ·) by
        rw [List.map_add_range']; simp]
  unfold total
  simp only [List.foldl_map, shift]

theorem flatten (f : Leaf) (base : Word) (n : Nat) (positive : 0 < n) :
    tree f base n = total (item f base) (List.range' 0 n) := by
  induction n using Nat.strongRecOn generalizing base with
  | ind n ih =>
    rw [tree]
    split
    · have : n = 1 := by omega
      subst n
      simp [total, item, List.range'_succ]
    · rw [ih (n/2) (by omega) _ (by omega),
          ih (n-n/2) (by omega) _ (by omega), ← shifted]
      have join : List.range' 0 n =
          List.range' 0 (n/2) ++ List.range' (n/2) (n-n/2) := by
        simpa only [Nat.zero_add, Nat.add_sub_of_le (show n/2 ≤ n by omega)] using
          (List.range'_append_1 (s := 0) (m := n/2) (n := n-n/2)).symm
      rw [join]
      unfold total
      rw [List.foldl_append]
      exact (accumulate _ _ _).symm

theorem scheduled (f : Leaf) (base : Word) (n : Nat) (workers : List (List Nat))
    (coverage : workers.flatten.Perm (List.range' 0 n)) :
    tree f base n =
      if n ≤ 1 then f base (base + BitVec.ofNat 32 n)
      else total id (workers.map (total (item f base))) := by
  split
  · rw [tree, ite_eq_left (by assumption)]
  · rw [flatten f base n (by omega), sum_chunks]
    symm
    apply List.Perm.foldl_eq' coverage
    intro x _ y _ z
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (item f base x)]
end Sator.RecursiveSum
