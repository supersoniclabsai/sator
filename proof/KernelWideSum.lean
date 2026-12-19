import KernelWide

/-! Reduction on U64 payloads, with U32 indices. The worker ABI supplies
    two low-first words. A block has four 32-lane warps. -/
namespace Sator.KernelWide

def folded (n : Nat) (f : Nat → D) := total ((List.range' 0 n).map f)

theorem fold_one (f : Nat → D) : folded 1 f = f 0 := by
  change f 0 + (0 : D) = f 0
  exact BitVec.add_zero _

theorem fold_append (n m : Nat) (f : Nat → D) :
    folded (n+m) f = folded n f + folded m (fun i => f (n+i)) := by
  have cut : List.range' 0 (n+m) = List.range' 0 n ++ List.range' n m := by
    simpa only [Nat.zero_add] using (List.range'_append_1 (s := 0) (m := n) (n := m)).symm
  have shifted : List.range' n m = (List.range' 0 m).map (n + ·) := by
    rw [List.map_add_range', Nat.add_zero]
  unfold folded
  rw [cut, List.map_append, total_append, shifted, List.map_map]
  rfl

theorem fold_pair (n : Nat) (f g : Nat → D) :
    folded n (fun i => f i + g i) = folded n f + folded n g := by
  have aux (xs : List Nat) :
      total (xs.map fun i => f i + g i) = total (xs.map f) + total (xs.map g) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (f x + g x) + total (xs.map fun i => f i + g i) =
        (f x + total (xs.map f)) + (g x + total (xs.map g))
      rw [ih, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (g x),
          BitVec.add_comm (g x), BitVec.add_assoc]
  exact aux _

/-- At a distance d, only lanes below d contribute to subsequent stages.
    These lanes read their own value and the lane at the given distance. -/
def shuffle (d : Nat) (f : Nat → D) (i : Nat) : D :=
  let source := if i+d < 32 then i+d else i
  f i + join (lo (f source)) (hi (f source))

theorem half (d : Nat) (f : Nat → D) (live : d+d ≤ 32) :
    folded d (shuffle d f) = folded (d+d) f := by
  rw [fold_append, ← fold_pair]
  unfold folded
  apply congrArg total
  apply List.map_congr_left
  intro i hi
  have bound : i < d := by
    obtain ⟨k,hk,h⟩ := List.mem_range'.mp hi
    simp at h
    omega
  simp [shuffle, show d+i < 32 by omega, Nat.add_comm i d, roundtrip]

def warp (f : Nat → D) :=
  shuffle 1 (shuffle 2 (shuffle 4 (shuffle 8 (shuffle 16 f)))) 0

theorem warp_total (f : Nat → D) : warp f = folded 32 f := by
  unfold warp
  rw [← fold_one (shuffle 1 _), half 1 _ (by decide), half 2 _ (by decide), half 4 _ (by decide),
    half 8 _ (by decide), half 16 _ (by decide)]

theorem groups (n w : Nat) (f : Nat → D) :
    folded n (fun j => folded w (fun i => f (j*w+i))) = folded (n*w) f := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [Nat.succ_mul, fold_append n 1, ih, fold_one, Nat.add_zero, fold_append]

def block (f : Nat → D) :=
  let partials := fun j => warp (fun i => f (j*32+i))
  shuffle 1 (shuffle 2 partials) 0

theorem block_total (f : Nat → D) : block f = folded 128 f := by
  unfold block
  dsimp only
  rw [← fold_one (shuffle 1 _), half 1 _ (by decide), half 2 _ (by decide)]
  simp only [warp_total, groups]

/-- For each possible U32 count, even the final padded thread index fits
    in U32. An active thread reads the high plane at a 64-bit offset. -/
theorem padded_bounds {n b t : Nat} (size : n < 2^32)
    (active : b < (n+127)/128) (lane : t < 128) :
    b*128+t < 2^32 ∧ (b*128+t < n → 4*(n+(b*128+t))+3 < 2^64) := by omega

abbrev Leaf := W → W → D

def tree (f : Leaf) (base : W) (n : Nat) : D :=
  if n ≤ 1 then f base (base + BitVec.ofNat 32 n)
  else tree f base (n/2) + tree f (base + BitVec.ofNat 32 (n/2)) (n - n/2)
termination_by n
decreasing_by all_goals omega

def item (f : Leaf) (base : W) (i : Nat) :=
  let lo := base + BitVec.ofNat 32 i
  f lo (lo + 1)

theorem flatten (f : Leaf) (base : W) (n : Nat) (positive : 0 < n) :
    tree f base n = folded n (item f base) := by
  induction n using Nat.strongRecOn generalizing base with
  | ind n ih =>
    rw [tree]
    split
    · have : n = 1 := by omega
      subst n
      rw [fold_one]
      simp [item]
    · rw [ih (n/2) (by omega) _ (by omega), ih (n-n/2) (by omega) _ (by omega)]
      have cut := fold_append (n/2) (n-n/2) (item f base)
      rw [Nat.add_sub_of_le (by omega : n/2 ≤ n)] at cut
      rw [cut]
      apply congrArg (_ + ·)
      apply congrArg (folded _)
      funext i
      simp [item, BitVec.ofNat_add, BitVec.add_assoc]

theorem range_dispatch (f : Leaf) (base : W) (n : Nat) :
    tree f base n = if n ≤ 1 then f base (base + BitVec.ofNat 32 n)
      else folded n (item f base) := by
  split
  · rw [tree, ite_eq_left (by assumption)]
  · exact flatten f base n (by omega)

#print axioms half
#print axioms warp_total
#print axioms block_total
#print axioms padded_bounds
#print axioms range_dispatch
end Sator.KernelWide
