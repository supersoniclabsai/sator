import Kernel

/-! CPU scheduling and local loop transforms. A chunk is a contiguous
    half-open range. Each worker consumes a subset of the chunk sequence.
    The order of visits inside each scalar lane is fixed. -/
namespace Sator.Threading
open Kernel

variable {α σ : Type}

/-- The caller takes a share of the team. Nested invocations stay local. -/
def team (workers jobs : Nat) (localJob cheap : Bool) :=
  if localJob || jobs ≤ 1 then 1
  else if cheap then min workers (max (jobs/16384) 1)
  else min workers jobs

theorem team_limit (w n : Nat) (localJob cheap : Bool) (pos : 0 < w) (live : 0 < n) :
    0 < team w n localJob cheap ∧ team w n localJob cheap ≤ w ∧
    team w n localJob cheap ≤ n ∧
    (team w n localJob cheap - 1) + 1 = team w n localJob cheap := by
  unfold team
  split
  · omega
  · split <;> omega

theorem nested (w n : Nat) (cheap : Bool) : team w n true cheap = 1 := by rfl

theorem short_local (w n : Nat) (pos : 0 < w) (small : n < 32768) :
    team w n false true = 1 := by
  simp only [team, Bool.false_or, decide_eq_true_eq, ite_true]
  split <;> omega

theorem min_work (w n : Nat) (many : 1 < team w n false true) :
    16384 * team w n false true ≤ n := by
  simp only [team, Bool.false_or, decide_eq_true_eq, ite_true] at *
  split at many <;> split <;> omega

theorem claim (done : List α) (next : α) (pending all : List α)
    (partition : done ++ next :: pending = all) (one : all.Nodup) :
    (done ++ [next]) ++ pending = all ∧ next ∉ done ∧ next ∉ pending := by
  subst all
  simp only [List.nodup_append, List.nodup_cons] at one
  simp only [List.append_assoc, List.singleton_append]
  grind

theorem split_job (base left right : Nat) :
    List.range' base left ++ List.range' (base+left) right =
    List.range' base (left+right) := List.range'_append_1

/-- On nonempty inputs `ceilDiv` avoids adding to a possibly maximal n. -/
def ceilDiv (n d : Nat) : Nat := (n-1) / d + 1

theorem ceil_iff {n d : Nat} (pos : 0 < n) (den : 0 < d) (k : Nat) :
    ceilDiv n d ≤ k ↔ n ≤ k*d := by
  unfold ceilDiv
  rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul den]
  omega

theorem covers {n d : Nat} (pos : 0 < n) (den : 0 < d) :
    n ≤ ceilDiv n d * d := (ceil_iff pos den _).mp (Nat.le_refl _)

theorem claim_bound (w n : Nat) (cheap : Bool) (pos : 0 < n)
    (live : 0 < w) (limit : w ≤ 256) :
    let q := if cheap then w else w*32
    let g := ceilDiv n q
    ceilDiv n g ≤ q ∧ ceilDiv n g + w ≤ 8448 := by
  dsimp only
  have bound (q : Nat) (hq : 0 < q) : ceilDiv n (ceilDiv n q) ≤ q := by
    apply (ceil_iff pos (d := ceilDiv n q) (Nat.succ_pos _) q).mpr
    rw [Nat.mul_comm]
    exact covers pos hq
  split
  · have := bound w live
    omega
  · have := bound (w * 32) (by omega)
    omega

theorem claim_start {n g j : Nat} (pos : 0 < n) (den : 0 < g)
    (valid : j < ceilDiv n g) (fit : n < 2^32) :
    j*g < n ∧ j*g < 2^32 := by
  have := mt (ceil_iff pos den j).mpr (Nat.not_le.mpr valid)
  omega

theorem clipped_end (start g n limit : Nat) (fit : n ≤ limit) :
    min (min (start + g) limit) n = min (start + g) n := by omega

def partition (n g claims : Nat) : List (List Nat) :=
  (List.range claims).map (fun j => List.range' (j*g) (min g (n-j*g)))

theorem range_prefix (n g claims : Nat) :
    (partition n g claims).flatten = List.range' 0 (min n (claims*g)) := by
  unfold partition
  induction claims with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.succ_mul]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    by_cases enough : n ≤ k*g
    · simp [Nat.min_eq_left enough, Nat.min_eq_left (show n ≤ k*g + g by omega),
        Nat.sub_eq_zero_of_le enough]
    · rw [Nat.min_eq_right (show k*g ≤ n by omega),
        show min n (k*g+g) = k*g+min g (n-k*g) by omega, ← split_job]
      simp

theorem complete_ranges {n g : Nat} (pos : 0 < n) (den : 0 < g) :
    (partition n g (ceilDiv n g)).flatten = List.range n := by
  rw [range_prefix, Nat.min_eq_left (covers pos den), List.range_eq_range']

theorem progress (start n grain : Nat) (live : start < n) (positive : 0 < grain) :
    start < min (start+grain) n ∧ min (start+grain) n ≤ n ∧
    n - min (start+grain) n < n-start := by omega

theorem no_overlap {a b len i j n : Nat}
    (endBefore : a + len ≤ b) (l : i < len) (r : b+j < n) :
    a+i < b+j ∧ a+i < n := by omega

theorem disjoint_writes (old : Buffer α) {i j : Nat} (x y : α) (order : i < j) :
    (write old i x).bind (fun t => write t j y) =
    (write old j y).bind (fun t => write t i x) :=
  exclusive old x y (Nat.ne_of_lt order)

theorem ordered_map (f : Nat → α) (chunks : List (List Nat)) (n : Nat)
    (complete : chunks.flatten = List.range n) :
    (chunks.map (List.map f)).flatten = (List.range n).map f := by
  rw [map_chunks, complete]

/-- A worker's local accumulation can join the caller in any order.
    The reduction operator is unsigned wrapping addition. -/
theorem balanced_sum (f : Nat → Word) (workers chunks : List (List Nat)) (n : Nat)
    (complete : chunks.flatten = List.range n)
    (sched : workers.flatten.Perm chunks.flatten) :
    total id (workers.map (total f)) = total f (List.range n) := by
  rw [sum_chunks, ← complete]
  apply List.Perm.foldl_eq' sched
  intro x _ y _ z
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (f x)]

def publish (results : List Bool) (out : α) : Option α :=
  if results.all id then some out else none

theorem worker_failure (results : List Bool) (out : α) (bad : false ∈ results) :
    publish results out = none := by
  unfold publish
  split
  · rename_i ok
    have impossible := List.all_eq_true.mp ok false bad
    contradiction
  · rfl

/-- A pointwise step models the full ordered scalar statement list including
    every rounding, update and pure function call in one iteration. -/
def packedStep (step : Nat → σ → σ) (v : Fin 4 → σ) (i : Nat) : Fin 4 → σ :=
  fun k => step i (v k)

theorem lockstep (step : Nat → σ → σ) (iters : List Nat)
    (v : Fin 4 → σ) (k : Fin 4) :
    iters.foldl (packedStep step) v k =
    iters.foldl (fun s i => step i s) (v k) := by
  induction iters generalizing v with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons, ih]
    rfl

theorem vector_results (step : Nat → σ → σ) (init : Nat → σ) (finish : σ → α)
    (base : Nat) (iters : List Nat) (k : Fin 4) :
    finish ((iters.foldl (packedStep step) (fun j => init (base + j.val))) k) =
    finish (iters.foldl (fun s i => step i s) (init (base + k.val))) := by
  rw [lockstep]

theorem lanes {n g : Nat} (group : g < n/4) (k : Fin 4) (fit : n < 2^32) :
    4*g+k.val < n ∧ 4*g+k.val < 2^32 ∧
    (4*g+k.val)/4 = g ∧ (4*g+k.val)%4 = k.val := by omega

theorem tail (start n : Nat) :
    List.range' start (4*(n/4)) ++ List.range' (start+4*(n/4)) (n%4) =
    List.range' start n ∧ n%4 < 4 := by
  rw [split_job, Nat.div_add_mod]
  exact ⟨rfl, Nat.mod_lt _ (by decide)⟩

/-- Every row decomposes into a guarded first column, interior, and
    guarded last column. Concatenation preserves the order of updates. -/
theorem row_order (base w : Nat) (size : 2 ≤ w) :
    [base] ++ List.range' (base+1) (w-2) ++ [base+w-1] = List.range' base w := by
  have one : List.range' base 1 = [base] := rfl
  have last : List.range' (base+(1+(w-2))) 1 = [base+w-1] := by
    rw [show base+(1+(w-2)) = base+w-1 by omega]
    rfl
  rw [← one, split_job, ← last, split_job, show 1+(w-2)+1 = w by omega]

theorem row_major (base w rows : Nat) :
    ((List.range rows).map (fun r => List.range' (base+r*w) w)).flatten =
      List.range' base (rows*w) := by
  induction rows with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [split_job, Nat.succ_mul]

theorem guarded_indices {j width rows : Nat} (valid : j < rows*width) (w : 0 < width) :
    let col := j % width
    let row := j / width
    let limit := rows * width
    (if col = 0 then 0 else 1) ≤ j ∧
    j - (if col = 0 then 0 else 1) < limit ∧
    j + (if col = width-1 then 0 else 1) < limit ∧
    (if row = 0 then 0 else width) ≤ j ∧
    j - (if row = 0 then 0 else width) < limit ∧
    j + (if row = rows-1 then 0 else width) < limit := by
  dsimp only
  have rem := Nat.mod_lt j w
  have pos : j / width < rows := (Nat.div_lt_iff_lt_mul w).mpr valid
  have part := Nat.mod_add_div' j width
  have succ := Nat.mul_le_mul_right width pos
  rw [Nat.succ_mul] at succ
  have top : j/width ≠ 0 → width ≤ j := by
    intro diff
    exact Nat.le_of_not_gt (fun lt => diff (Nat.div_eq_of_lt lt))
  have bot : j/width ≠ rows-1 → j+width < rows*width := by
    intro diff
    have less : (j/width+1)+1 ≤ rows := by
      generalize j / width = r at pos diff ⊢
      omega
    have enough := Nat.mul_le_mul_right width less
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at enough
    omega
  have first : j % width ≠ 0 → 1 ≤ j := by
    intro diff
    by_cases zero : j = 0
    · simp [zero] at diff
    · omega
  split <;> split <;> split <;> split <;> omega

theorem coordinate (j bits : Nat) :
    j &&& (2^bits - 1) = j % 2^bits ∧ j >>> bits = j / 2^bits :=
  ⟨Nat.and_two_pow_sub_one_eq_mod .., Nat.shiftRight_eq_div_pow ..⟩

theorem mask_identity {index bits : Nat} (inside : index < 2^bits) :
    index &&& (2^bits - 1) = index := Nat.and_two_pow_sub_one_of_lt_two_pow inside

theorem row_coordinates {r c w : Nat} (inside : c < w) :
    (r*w+c)/w = r ∧ (r*w+c)%w = c := by
  constructor
  · apply Nat.div_eq_of_lt_le (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt inside]

theorem aligned_vertical {r c w rows : Nat} :
    (if r = 0 then r*w else r*w - w) + c =
      r*w+c - (if r = 0 then 0 else w) ∧
    (if r = rows-1 then r*w else r*w + w) + c =
      r*w+c + (if r = rows-1 then 0 else w) := by
  have top : r ≠ 0 → w ≤ r*w := by
    intro h
    have p := Nat.mul_le_mul_right w (show 1 ≤ r by omega)
    simpa using p
  split <;> split <;> omega

theorem aligned_horizontal {r c w : Nat} :
    (r*w+c - (if c = 0 then 0 else 1) =
      if c = 0 then r*w else r*w+c-1) ∧
    (r*w+c + (if c = w-1 then 0 else 1) =
      if c = w-1 then r*w+(w-1) else r*w+c+1) := by
  split <;> split <;> omega

theorem loop_state (step : σ → Nat → σ) (s : σ) (w rows : Nat) :
    ((List.range rows).map (fun r => List.range' (0+r*w) w)).flatten.foldl step s =
      (List.range' 0 (rows*w)).foldl step s := by rw [row_major]

theorem shifted_word (j d : Word) (lower : d.toNat ≤ j.toNat)
    (upper : j.toNat + d.toNat < 2^32) :
    (j-d).toNat = j.toNat - d.toNat ∧
    (j+d).toNat = j.toNat + d.toNat :=
  ⟨BitVec.toNat_sub_of_le lower, BitVec.toNat_add_of_lt upper⟩

#print axioms team_limit
#print axioms nested
#print axioms short_local
#print axioms min_work
#print axioms claim
#print axioms split_job
#print axioms ceil_iff
#print axioms covers
#print axioms claim_bound
#print axioms claim_start
#print axioms clipped_end
#print axioms range_prefix
#print axioms complete_ranges
#print axioms progress
#print axioms no_overlap
#print axioms disjoint_writes
#print axioms ordered_map
#print axioms balanced_sum
#print axioms worker_failure
#print axioms lockstep
#print axioms vector_results
#print axioms lanes
#print axioms tail
#print axioms row_order
#print axioms row_major
#print axioms guarded_indices
#print axioms coordinate
#print axioms mask_identity
#print axioms row_coordinates
#print axioms aligned_vertical
#print axioms aligned_horizontal
#print axioms loop_state
#print axioms shifted_word

end Sator.Threading
