import Threading

/-! Worker budgets and the disjoint mutable blocks of a checked sweep.
    Block sizes count whole rows. The cost only selects a schedule. -/
namespace Sator.IndexedDispatch

structure Charge where
  loads : Nat
  binary : Nat
  stores : Nat

def Charge.units (a : Charge) := a.loads + a.binary + a.stores

/-- A binding charges its expression, an assignment also charges its store.
    A syntactic cell load and a binary operator each have their own bound
    from the parser's expression budget. -/
theorem group_bound {actions : List Charge}
    (size : actions.length ≤ 128)
    (checked : ∀ a ∈ actions, a.loads ≤ 128 ∧ a.binary ≤ 128 ∧ a.stores ≤ 1) :
    (actions.map Charge.units).sum ≤ 65536 := by
  have estimate : (actions.map Charge.units).sum ≤ actions.length * 257 := by
    clear size
    induction actions with
    | nil => simp
    | cons a rest ih =>
      have ha := checked a (by simp)
      have tail := ih (fun b hb => checked b (List.mem_cons_of_mem _ hb))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Charge.units]
      omega
  omega

theorem work_bound {n cost : Nat} (rows : n ≤ 1048576) (units : cost ≤ 65536) :
    n * cost ≤ 2^36 ∧ n * cost < 2^64 ∧ n * cost / 1500000 ≤ 45812 := by
  have := Nat.mul_le_mul rows units
  omega

theorem work_u64 {n cost : UInt64} (rows : n.toNat ≤ 1048576) (units : cost.toNat ≤ 65536) :
    (n * cost / 1500000).toNat = n.toNat * cost.toNat / 1500000 := by
  rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt (work_bound rows units).2.1,
      show (1500000 : UInt64).toNat = 1500000 by decide]

/-- On an empty input the caller returns directly. On a nonempty input,
    slots include the caller. The actual block count may be smaller. -/
def team (limit n cost : Nat) :=
  if n = 0 then 1 else min limit (min n (max 1 (n * cost / 1500000)))

def grain (limit n cost : Nat) :=
  if n = 0 then 0 else Threading.ceilDiv n (team limit n cost)

def count (limit n cost : Nat) :=
  if n = 0 then 0 else Threading.ceilDiv n (grain limit n cost)

def chunks (limit n cost : Nat) :=
  Threading.partition n (grain limit n cost) (count limit n cost)

variable {limit n cost j : Nat}

/-- The range model uses (n-1)/d+1. This is the quotient plus one
    precisely when there is a remainder, as for unsigned div_ceil. -/
theorem ceiling {d : Nat} (live : 0 < n) (pos : 0 < d) :
    Threading.ceilDiv n d = n / d + (if n % d = 0 then 0 else 1) := by
  have eq := Nat.div_add_mod' n d
  have rem := Nat.mod_lt n pos
  have upper := Threading.covers live pos
  have lower : n / d ≤ Threading.ceilDiv n d := by
    apply Classical.byContradiction
    intro bad
    have h := Nat.mul_le_mul_right d (show Threading.ceilDiv n d + 1 ≤ n / d by omega)
    rw [Nat.succ_mul] at h
    omega
  split
  · apply Nat.le_antisymm
    · rw [Nat.add_zero, Threading.ceil_iff live pos]
      omega
    · omega
  · apply Nat.le_antisymm
    · rw [Threading.ceil_iff live pos, Nat.succ_mul]
      omega
    · have ne : Threading.ceilDiv n d ≠ n / d := by
        intro equal
        rw [equal] at upper
        omega
      omega

theorem empty (limit cost : Nat) :
    team limit 0 cost = 1 ∧ grain limit 0 cost = 0 ∧ count limit 0 cost = 0 ∧
    chunks limit 0 cost = [] := by
  simp [team, grain, count, chunks, Threading.partition]

theorem slots (valid : 0 < limit) (live : 0 < n) :
    0 < team limit n cost ∧ team limit n cost ≤ limit ∧ team limit n cost ≤ n := by
  simp only [team, (Nat.ne_of_gt live), ite_false]
  omega

theorem parallel_iff (limit n cost : Nat) :
    1 < team limit n cost ↔ 1 < limit ∧ 1 < n ∧ 3000000 ≤ n * cost := by
  unfold team
  split
  · subst n
    simp
  · omega

theorem work_per_slot (many : 1 < team limit n cost) :
    team limit n cost * 1500000 ≤ n * cost := by
  unfold team at *
  split at many
  · contradiction
  · split <;> omega

theorem grain_bounds (valid : 0 < limit) (live : 0 < n) :
    0 < grain limit n cost ∧ grain limit n cost ≤ n := by
  have pos := (slots (cost := cost) valid live).1
  rw [grain, ite_eq_right (Nat.ne_of_gt live)]
  exact ⟨Nat.succ_pos _, (Threading.ceil_iff live pos _).mpr (Nat.le_mul_of_pos_right _ pos)⟩

theorem blocks (valid : 0 < limit) (live : 0 < n) :
    0 < count limit n cost ∧ count limit n cost ≤ team limit n cost := by
  have den := (grain_bounds (cost := cost) valid live).1
  have slotsPos := (slots (cost := cost) valid live).1
  rw [count, ite_eq_right (Nat.ne_of_gt live)]
  refine ⟨Nat.succ_pos _, (Threading.ceil_iff live den _).mpr ?_⟩
  rw [Nat.mul_comm, grain, ite_eq_right (Nat.ne_of_gt live)]
  exact Threading.covers live slotsPos

theorem total_blocks (limit n cost : Nat) :
    (chunks limit n cost).length = count limit n cost := by
  simp [chunks, Threading.partition]

theorem complete (h : 0 < limit) : (chunks limit n cost).flatten = List.range n := by
  by_cases zero : n = 0
  · subst n
    simp [(empty limit cost).2.2.2]
  · have live := Nat.pos_of_ne_zero zero
    rw [chunks, count, ite_eq_right zero]
    exact Threading.complete_ranges live (grain_bounds h live).1

theorem completion (h : 0 < limit) {done : List (List Nat)}
    (order : done.Perm (chunks limit n cost)) : done.flatten.Perm (List.range n) := by
  rw [← complete (cost := cost) h]
  exact order.flatten

/-- Every completed order covers each valid row exactly once. No two
    workers, including the caller, can share a row. -/
theorem exclusive (h : 0 < limit) {done : List (List Nat)}
    (order : done.Perm (chunks limit n cost)) :
    (∀ i, i ∈ done.flatten ↔ i < n) ∧ done.flatten.Nodup ∧
    done.Pairwise (fun a b => ∀ i ∈ a, ∀ j ∈ b, i ≠ j) := by
  have all := completion h order
  have once := all.nodup_iff.mpr List.nodup_range
  exact ⟨fun i => all.mem_iff.trans List.mem_range, once, (List.pairwise_flatten.mp once).2⟩

theorem serial (valid : 0 < limit) (live : 0 < n) (one : team limit n cost = 1) :
    grain limit n cost = n ∧ chunks limit n cost = [List.range n] := by
  have g : grain limit n cost = n := by
    rw [grain, ite_eq_right (Nat.ne_of_gt live), one, Threading.ceilDiv, Nat.div_one]
    omega
  have q := blocks (cost := cost) valid live
  have eq : count limit n cost = 1 := by omega
  refine ⟨g, ?_⟩
  simp [chunks, Threading.partition, eq, g, List.range_eq_range']

theorem chunk_at (idx : j < (chunks limit n cost).length) :
    (chunks limit n cost)[j] =
      List.range' (j * grain limit n cost) (min (grain limit n cost) (n-j*grain limit n cost)) := by
  simp [chunks, Threading.partition]

theorem caller (valid : 0 < limit) (live : 0 < n) (bound : limit ≤ 256) :
    (chunks limit n cost).head? = some (List.range (grain limit n cost)) ∧
    (chunks limit n cost).tail.length + 1 = count limit n cost ∧
    (chunks limit n cost).tail.length < limit ∧
    (chunks limit n cost).tail.length ≤ 255 := by
  have q := blocks (cost := cost) valid live
  have cap := (slots (cost := cost) valid live).2.1
  have fits := (grain_bounds (cost := cost) valid live).2
  refine ⟨?_, ?_⟩
  · have h := q.1
    obtain ⟨r, eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rw [chunks, Threading.partition, eq, List.range_eq_range', List.range'_succ]
    simp [Nat.min_eq_left fits, List.range_eq_range']
  · rw [List.length_tail, total_blocks]
    omega

/-- The exclusive end is clipped to the row count. Positive block widths
    and nonempty starts preclude an empty last worker. -/
theorem interval (valid : 0 < limit) (idx : j < (chunks limit n cost).length) :
    let g := grain limit n cost
    let lo := j*g
    let hi := min ((j+1)*g) n
    lo < hi ∧ hi ≤ n ∧
    (chunks limit n cost)[j].length = hi - lo ∧
    (chunks limit n cost)[j].length ≤ g ∧
    (∀ i, i ∈ (chunks limit n cost)[j] ↔ lo ≤ i ∧ i < hi) := by
  have live : 0 < n := by
    apply Classical.byContradiction
    intro bad
    have eq : n = 0 := by omega
    rw [eq, total_blocks, (empty limit cost).2.2.1] at idx
    omega
  have den := (grain_bounds (cost := cost) valid live).1
  have inside := idx
  rw [total_blocks, count, ite_eq_right (Nat.ne_of_gt live)] at inside
  have start : j * grain limit n cost < n := by
    have := mt (Threading.ceil_iff live den j).mpr (Nat.not_le.mpr inside)
    omega
  simp only [chunk_at idx, List.length_range', List.mem_range'_1, Nat.succ_mul]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  intro i
  omega

theorem endpoints (valid : 0 < limit) (idx : j < (chunks limit n cost).length)
    (rows : n ≤ 1048576) :
    let g := grain limit n cost
    j*g < n ∧ j+1 < 2^32 ∧ (j+1)*g < 2^32 ∧ (j+1)*g < 2^64 := by
  have live := (interval valid idx).1
  have pos : 0 < n := by omega
  have width := (grain_bounds (cost := cost) valid pos).2
  have cnt := (blocks (cost := cost) valid pos).2
  have cap := (slots (cost := cost) valid pos).2.2
  rw [total_blocks] at idx
  dsimp only
  rw [Nat.succ_mul]
  omega

theorem unpublished (status : List Bool) (x : α) (failed : false ∈ status) :
    Threading.publish status x = none :=
  Threading.worker_failure status x failed

example : team 64 3201 30000 = 64 ∧ grain 64 3201 30000 = 51 ∧ count 64 3201 30000 = 63 := by
  decide

#print axioms group_bound
#print axioms work_u64
#print axioms ceiling
#print axioms parallel_iff
#print axioms work_per_slot
#print axioms blocks
#print axioms caller
#print axioms serial
#print axioms complete
#print axioms completion
#print axioms exclusive
#print axioms interval
#print axioms endpoints
#print axioms unpublished

end Sator.IndexedDispatch
