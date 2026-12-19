import Threading

/-! Within a CPU worker, prepare four independent scalar inputs together.
    Reject a prefix unless it is total and can read only immutable captures
    and the current loop index. Commit the checked suffixes in scalar order. -/
namespace Sator.Dispatch
open Threading

variable {σ α ε γ : Type}

def starts (lo n : Nat) := (List.range (n/4)).map (fun g => lo+g*4)

def ranges (lo n : Nat) :=
  (starts lo n).map (fun s => List.range' s 4) ++
    [List.range' (lo+n/4*4) (n%4)]

theorem ordered (lo n : Nat) : (ranges lo n).flatten = List.range' lo n := by
  unfold ranges starts
  rw [List.map_map]
  simp only [Function.comp_def, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, row_major, split_job]
  rw [Nat.mul_comm (n/4), Nat.div_add_mod]

theorem group_bounds {lo hi g : Nat} (group : g < (hi-lo)/4)
    (fit : hi < 2^32) (lane : Fin 4) :
    let base := lo + g*4
    lo ≤ base ∧ base + lane.val < hi ∧ base + 4 ≤ hi ∧ base + 4 < 2^32 := by
  dsimp only
  omega

theorem tail_bounds (lo hi : Nat) (a : lo < 2^32) (b : hi < 2^32) :
    let stop := lo + (hi-lo)/4*4
    stop < 2^32 ∧ (hi-stop) < 4 ∧
    (lo ≤ hi → stop ≤ hi) ∧ (hi < lo → stop = lo) ∧
    stop + (hi-stop) = lo + (hi-lo) := by dsimp only; omega

theorem packet_size {lo n : Nat} {packet : List Nat} (mem : packet ∈ ranges lo n) :
    packet.length ≤ 4 := by
  simp [ranges] at mem
  rcases mem with ⟨s, _, rfl⟩ | rfl
  · simp
  · simp only [List.length_range']
    omega

/-- The caller supplies only copied, unchanged captures. A helper can
    consume separate private states with the same iteration range. -/
def prepare (init : γ → Nat → σ) (step : Nat → σ → σ) (iters : List Nat)
    (finish : σ → α) (capture : γ) (i : Nat) :=
  finish (iters.foldl (fun s j => step j s) (init capture i))

theorem lockstep_result (init : γ → Nat → σ) (step : Nat → σ → σ)
    (iters : List Nat) (finish : σ → α) (capture : γ) (base : Nat) (k : Fin 4) :
    finish ((iters.foldl (packedStep step)
      (fun j => init capture (base + j.val))) k) =
      prepare init step iters finish capture (base + k.val) :=
  vector_results step (init capture) finish base iters k

theorem read_unchanged (evaluate : γ → Nat → α) (capture : σ → γ)
    (state start : σ) (same : capture state = capture start) (i : Nat) :
    evaluate (capture state) i = evaluate (capture start) i := by rw [same]

/-- Model checked state transitions. A prefix cannot consult this state.
    A suffix may branch, update an accumulator, or stop with an error. -/
abbrev Transition (ε σ α : Type) := σ → Nat → α → Except ε σ

def commit (f : Transition ε σ α) (s : Except ε σ) (x : Nat × α) :=
  s.bind (fun t => f t x.1 x.2)

def scalar (p : Nat → α) (f : Transition ε σ α) (s : Except ε σ) (is : List Nat) :=
  is.foldl (fun r i => commit f r (i,p i)) s

def group (p : Nat → α) (f : Transition ε σ α) (s : Except ε σ) (is : List Nat) :=
  (is.map (fun i => (i,p i))).foldl (commit f) s

theorem local_result (p : Nat → α) (f : Transition ε σ α)
    (s : Except ε σ) (is : List Nat) : group p f s is = scalar p f s is := by
  simp [group, scalar, List.foldl_map]

theorem concatenation (p : Nat → α) (f : Transition ε σ α)
    (s : Except ε σ) (xs : List (List Nat)) :
    xs.foldl (group p f) s = scalar p f s xs.flatten := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, local_result, ih, List.flatten_cons]
    simp only [scalar, List.foldl_append]

theorem ordered_result (p : Nat → α) (f : Transition ε σ α)
    (s : Except ε σ) (lo hi : Nat) :
    (ranges lo (hi-lo)).foldl (group p f) s = scalar p f s (List.range' lo (hi-lo)) := by
  rw [concatenation, ordered]

/-- A cost decision is made after the dependence check. An assignment
    to a private binary32 cell can qualify a short step. -/
def useGroups (updatesFloat : Bool) (cost : Nat) : Bool :=
  decide ((if updatesFloat then 8 else 12) ≤ cost)

theorem short_step (updatesFloat : Bool) (cost : Nat) (short : cost < 12) :
    useGroups updatesFloat cost = true ↔ updatesFloat = true ∧ 8 ≤ cost := by
  cases updatesFloat <;> simp [useGroups, Nat.not_le.mpr short]

theorem selected_result (updatesFloat : Bool) (cost lo hi : Nat)
    (p : Nat → α) (f : Transition ε σ α) (s : Except ε σ) :
    (if useGroups updatesFloat cost then (ranges lo (hi-lo)).foldl (group p f) s
      else scalar p f s (List.range' lo (hi-lo))) =
        scalar p f s (List.range' lo (hi-lo)) := by
  rw [ordered_result, ite_self]

theorem stopped (p : Nat → α) (f : Transition ε σ α)
    (e : ε) (is : List Nat) : scalar p f (.error e) is = .error e := by
  induction is with
  | nil => rfl
  | cons i is ih => exact ih

theorem first_error (p : Nat → α) (f : Transition ε σ α)
    (s : Except ε σ) (lo hi : Nat) (before after : List Nat) (i : Nat) (e : ε)
    (split : List.range' lo (hi-lo) = before ++ i :: after)
    (failed : commit f (scalar p f s before) (i,p i) = .error e) :
    (ranges lo (hi-lo)).foldl (group p f) s = .error e := by
  rw [ordered_result, split]
  unfold scalar
  rw [List.foldl_append, List.foldl_cons]
  change scalar p f (commit f (scalar p f s before) (i,p i)) after = .error e
  rw [failed, stopped]

theorem constant_divisor (x d : Nat) (positive : 0 < d) :
    (if d = 0 then none else some (x/d, x%d)) = some (x/d, x%d) := by
  simp [Nat.ne_of_gt positive]

theorem bounded_locals (num : Nat) (budget : num ≤ 32) : 4*num ≤ 128 := by omega

/-- All lanes in a group have the same inner step count. At most three
    prepared results can go unused after the first checked failure. -/
theorem unused_after_stop {lo n : Nat} {packet : List Nat} (mem : packet ∈ ranges lo n)
    (before after : List Nat) (failed steps : Nat) (split : packet = before ++ failed :: after) :
    after.length ≤ 3 ∧ after.length * steps ≤ 3 * steps := by
  have bound := packet_size mem
  rw [split, List.length_append, List.length_cons] at bound
  have count : after.length ≤ 3 := by omega
  exact ⟨count, Nat.mul_le_mul_right steps count⟩

/-- The compiler reserves headroom only when the original source fits. -/
theorem start_allowance (original limit extra : Nat) :
    let remaining := min (limit-original) extra
    remaining ≤ extra ∧ original + remaining ≤ max original limit ∧
    (limit ≤ original → remaining = 0) := by dsimp only; omega

/-- Charging positive growth once per replaced body preserves a common
    upper bound for the total size plus the remaining allowance. -/
theorem charge_preserves (size remaining limit old new : Nat)
    (within : size + remaining ≤ limit) (included : old ≤ size)
    (fit : new - old ≤ remaining) :
    size - old + new + (remaining - (new-old)) ≤ limit := by omega

#print axioms ordered
#print axioms group_bounds
#print axioms tail_bounds
#print axioms packet_size
#print axioms lockstep_result
#print axioms read_unchanged
#print axioms local_result
#print axioms concatenation
#print axioms ordered_result
#print axioms short_step
#print axioms selected_result
#print axioms stopped
#print axioms first_error
#print axioms constant_divisor
#print axioms bounded_locals
#print axioms unused_after_stop
#print axioms start_allowance
#print axioms charge_preserves

end Sator.Dispatch
