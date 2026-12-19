import Std

/-! A three-phase schedule for a scalar net template.
    An installed call writes a fresh scalar after its subtree completes.
    Swaps below apply to completed, pure producers. -/
namespace Sator.Fork

variable {α σ : Type}

abbrev Store (α : Type) := Nat → α

structure Task (α : Type) where
  inputs : List Nat
  outputs : List Nat
  value : List α → Nat → α

def execute (t : Task α) (s : Store α) : Store α :=
  fun i => if i ∈ t.outputs then t.value (t.inputs.map s) i else s i

def Independent (x y : Task α) : Prop :=
  (∀ i ∈ x.inputs, i ∉ y.outputs) ∧
  (∀ i ∈ y.inputs, i ∉ x.outputs) ∧
  (∀ i ∈ x.outputs, i ∉ y.outputs)

theorem stable_reads (t : Task α) (s : Store α) (reads : List Nat)
    (safe : ∀ i ∈ reads, i ∉ t.outputs) :
    reads.map (execute t s) = reads.map s := by
  apply List.map_congr_left
  intro i hi
  simp [execute, safe i hi]

theorem swap (x y : Task α) (s : Store α) (ind : Independent x y) :
    execute x (execute y s) = execute y (execute x s) := by
  have hx := stable_reads y s x.inputs ind.1
  have hy := stable_reads x s y.inputs ind.2.1
  funext i
  simp only [execute, hx, hy]
  by_cases ix : i ∈ x.outputs
  · simp [ix, ind.2.2 i ix]
  · simp [ix]

def finish (xs : List (Task α)) (s : Store α) :=
  xs.foldl (fun t a => execute a t) s

/-- One phase moves each of its producers past independent earlier tasks. -/
inductive Schedule : List (Task α) → List (Task α) → Prop
  | same (xs) : Schedule xs xs
  | exchange (pre post) (x y) (ok : Independent x y) :
      Schedule (pre ++ x :: y :: post) (pre ++ y :: x :: post)
  | chain {xs ys zs} : Schedule xs ys → Schedule ys zs → Schedule xs zs

theorem reorder {xs ys : List (Task α)} (moves : Schedule xs ys) (s : Store α) :
    finish xs s = finish ys s := by
  induction moves with
  | same => rfl
  | exchange pre post x y ok =>
    simp only [finish, List.foldl_append, List.foldl_cons, swap x y _ ok]
  | chain _ _ left right => exact left.trans right

theorem ordered_join (body initial calls final : List (Task α)) (s : Store α)
    (split : Schedule body (initial ++ calls ++ final))
    (done : List (Task α)) (complete : Schedule calls done) :
    finish final (finish done (finish initial s)) = finish body s := by
  rw [reorder split, ← reorder complete]
  simp [finish, List.foldl_append]

theorem spread {tasks : List (Task α)} {arg : Nat}
    (untouched : ∀ t ∈ tasks, arg ∉ t.outputs) (s : Store α) :
    finish tasks s arg = s arg := by
  induction tasks generalizing s with
  | nil => rfl
  | cons t ts ih =>
    change finish ts (execute t s) arg = _
    rw [ih (fun a h => untouched a (List.mem_cons_of_mem _ h))]
    simp [execute, untouched t (by simp)]

/-- All children use only the state after the initial operations. -/
theorem shared_args (tasks : List (Task α)) (reads : List Nat) (s : Store α)
    (ok : ∀ i ∈ reads, ∀ t ∈ tasks, i ∉ t.outputs) :
    reads.map (finish tasks s) = reads.map s := by
  apply List.map_congr_left
  intro i hi
  exact spread (ok i hi) s

def target (yes : Nat) (branch : Option (Bool × Nat)) : Nat :=
  match branch with
  | some (false, no) => no
  | _ => yes

theorem choose (yes no : Nat) (b : Bool) (install : Nat → α) :
    install (target yes (some (b,no))) = if b then install yes else install no := by
  cases b <;> rfl

theorem direct (yes : Nat) (install : Nat → α) :
    install (target yes none) = install yes := rfl

inductive Action where
  | literal | copy | erase | binary | select | call (arity : Nat) | branch (args : Nat)

inductive Event where
  | principal | erase | tick

def events : Action → List Event
  | .literal => []
  | .copy => [.principal]
  | .erase => [.erase]
  | .binary => [.principal, .principal]
  | .select => [.principal, .erase]
  | .call 0 => [.tick]
  | .call (n+1) => List.replicate (n+1) .principal
  | .branch n => .principal :: List.replicate n .principal

def cost : Action → Nat
  | .literal => 0
  | .copy | .erase => 1
  | .binary | .select => 2
  | .call n => max 1 n
  | .branch n => 1 + n

theorem event_count (a : Action) : (events a).length = cost a := by
  cases a with
  | call n => cases n <;> simp [events, cost]
  | branch n => simp [events, cost, Nat.add_comm]
  | _ => rfl

theorem frame_charge (actions : List Action) :
    (actions.flatMap events).length = (actions.map cost).sum := by
  induction actions with
  | nil => rfl
  | cons a rest ih => simp [event_count, ih]

theorem output_charge (frames : List (List Action)) :
    ((frames.flatten.flatMap events) ++ [Event.principal]).length =
      (frames.flatten.map cost).sum + 1 := by
  rw [List.length_append, frame_charge]
  rfl

theorem wire_count (params : Nat) (outputs : List Nat) (ticks : Nat)
    (each : ∀ n ∈ outputs, n ≤ 2) :
    params + outputs.sum ≤ 2 * (params + outputs.length + ticks) := by
  induction outputs with
  | nil => simp; omega
  | cons n ns ih =>
    have a := each n (by simp)
    have b := ih (fun k h => each k (List.mem_cons_of_mem n h))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem reserve {used limit charge : Nat} (room : used ≤ limit)
    (fits : charge ≤ limit - used) :
    used + charge ≤ limit ∧ used + charge - charge = used := by omega

theorem bounded_wire_storage {live limit : Nat} (inside : live ≤ limit)
    (frames : List (Nat × Nat))
    (fit : ∀ x ∈ frames, x.2 ≤ 2*x.1)
    (reserved : (frames.map Prod.fst).sum = live) :
    (frames.map Prod.snd).sum ≤ 2*limit := by
  suffices bound : (frames.map Prod.snd).sum ≤ 2*(frames.map Prod.fst).sum by omega
  clear reserved
  induction frames with
  | nil => simp
  | cons x xs ih =>
    have a := fit x (by simp)
    have b := ih (fun y hy => fit y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons]
    omega

#print axioms stable_reads
#print axioms swap
#print axioms reorder
#print axioms ordered_join
#print axioms spread
#print axioms shared_args
#print axioms choose
#print axioms direct
#print axioms event_count
#print axioms frame_charge
#print axioms output_charge
#print axioms wire_count
#print axioms reserve
#print axioms bounded_wire_storage

end Sator.Fork
