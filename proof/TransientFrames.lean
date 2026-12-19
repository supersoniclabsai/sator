import ForkExecution

/-!
Local wire storage for CPU activations that either return immediately or
forward one owned query. The scheduling context may inspect the entire
result of each admission before deciding what to do next.
-/
namespace Sator.TransientFrames
open RecursiveGpu

abbrev Words := List Word

structure Query where
  target : Nat
  out : Nat
  args : Words

structure Parent where
  target : Nat
  out : Nat
  start : Nat
  next : Nat
  calls : Nat
  nodes : Nat

structure Lane where
  pending : Option Query
  stack : List Parent
  words : Words
  credit : Nat
  capacity : Nat
  used : Nat
  answer : Option Word

/-- A retained frame includes every single child with a nontrivial join.
An initializer and the leaf/forward action only see their own wire slice. -/
inductive Action where
  | leaf (finish : Words → Word)
  | forward (child : Words → Query)
  | retain (calls : Nat)

structure Frame where
  query : Query
  wires : Nat
  nodes : Nat
  charge : Nat
  init : Words → Words
  action : Action
  fits : query.args.length ≤ wires
  width : wires ≤ 2 * nodes
  positive : 0 < nodes
  preserves : ∀ w, (init w).length = w.length

inductive Outcome where
  | paused (lane : Lane)
  | space
  | ready (lane : Lane)

/-- Replace the prefix of an initialized slice with the incoming arguments. -/
def input (args : Words) (n : Nat) : Words :=
  args ++ List.replicate (n - args.length) 0

theorem input_length (f : Frame) : (input f.query.args f.wires).length = f.wires := by
  have := f.fits
  simp only [input, List.length_append, List.length_replicate]
  omega

theorem local_input (f : Frame) (slots : Nat) (small : f.wires ≤ slots) :
    (input f.query.args slots).take f.wires = input f.query.args f.wires := by
  unfold input
  rw [List.take_append, List.take_of_length_le f.fits, List.take_replicate]
  rw [Nat.min_eq_left (by omega)]

def appended (f : Frame) (saved : Words) : Words :=
  f.init ((saved ++ input f.query.args f.wires).drop saved.length)

def temporary (f : Frame) (slots : Nat) : Words :=
  f.init ((input f.query.args slots).take f.wires)

theorem exact_slice (f : Frame) (saved : Words) (slots : Nat) (small : f.wires ≤ slots) :
    temporary f slots = appended f saved ∧ (temporary f slots).length = f.wires := by
  simp only [temporary, appended, local_input f slots small, List.drop_left, f.preserves,
    input_length, and_self]

def advanceSibling : List Parent → List Parent
  | [] => []
  | p :: ps => { p with next := p.next + 1 } :: ps

def admit (f : Frame) (l : Lane) : Lane :=
  { l with pending := none
           stack := if l.pending.isSome then l.stack else advanceSibling l.stack
           credit := l.credit - f.charge
           used := l.used + f.nodes }

def release (f : Frame) (l : Lane) : Lane :=
  { l with used := l.used - f.nodes }

theorem exact_charge (f : Frame) (l : Lane) (pay : f.charge ≤ l.credit)
    (valid : l.used ≤ l.capacity) (room : f.nodes ≤ l.capacity - l.used) :
    let a := admit f l
    a.credit + f.charge = l.credit ∧ a.used ≤ l.capacity ∧
      (release f a).used = l.used ∧ (release f a).credit = a.credit := by
  have h := Fork.reserve valid room
  dsimp [admit, release]
  omega

theorem retained_bound (f : Frame) (l : Lane) (stack : l.stack.length ≤ l.used)
    (valid : l.used ≤ l.capacity) (room : f.nodes ≤ l.capacity - l.used) :
    l.stack.length + 1 ≤ l.capacity ∧ 2 * l.used + (appended f l.words).length ≤
      2 * l.capacity := by
  have bound := ForkExecution.stack_bound l.capacity _ _ _ _ stack f.width f.positive
    (Fork.reserve valid room).1
  simp only [appended, f.preserves, List.drop_left, input_length]
  exact ⟨bound.1, bound.2.1⟩

def deliver (l : Lane) (dest : Nat) (value : Word) : Lane :=
  match l.stack with
  | [] => { l with answer := some value }
  | p :: _ => { l with words := l.words.set (p.start + dest) value }

theorem root_answer (l : Lane) (dest : Nat) (v : Word) (root : l.stack = []) :
    (deliver l dest v).answer = some v ∧ (deliver l dest v).words = l.words := by
  simp [deliver, root]

theorem leaf_slot (l : Lane) (dest : Nat) (v : Word) (p : Parent) (ps : List Parent)
    (parent : l.stack = p :: ps) (valid : p.start + dest < l.words.length) :
    let result := (deliver l dest v).words
    result.length = l.words.length ∧ result[p.start + dest]? = some v ∧
      ∀ j, p.start + dest ≠ j → result[j]? = l.words[j]? := by
  simp only [deliver, parent, List.length_set, true_and]
  constructor
  · rw [List.getElem?_eq_getElem (by simpa only [List.length_set] using valid)]
    rw [List.getElem_set_self]
  · intro j ne
    exact List.getElem?_set_ne ne

def complete (f : Frame) (active : Lane) (w : Words) : Lane :=
  let restored := release f active
  match f.action with
  | .leaf finish => deliver restored f.query.out (finish w)
  | .forward child =>
    { restored with pending := some { child w with out := f.query.out } }
  | .retain calls =>
    let p : Parent := ⟨f.query.target, f.query.out, active.words.length, 0, calls, f.nodes⟩
    { active with stack := p :: active.stack, words := active.words ++ w }

theorem forwarded (f : Frame) (l : Lane) (child : Words → Query)
    (tail : f.action = .forward child) (w : Words) :
    let result := complete f (admit f l) w
    result.pending = some ⟨(child w).target, f.query.out, (child w).args⟩ ∧
      result.words = l.words ∧ result.used = l.used ∧
      result.stack = (if l.pending.isSome then l.stack else advanceSibling l.stack) := by
  simp [complete, tail, admit, release]

def ephemeral : Action → Bool
  | .leaf _ | .forward _ => true
  | .retain _ => false

/-- The ordinary path appends initialized words. Only retained parents
keep them after this step. Truncation must recover the previous prefix. -/
def stacked (f : Frame) (active : Lane) : Lane :=
  let w := appended f active.words
  let all := active.words ++ w
  let base := { active with words := all.take active.words.length }
  complete f base (all.drop active.words.length)

theorem stacked_eq (f : Frame) (active : Lane) :
    stacked f active = complete f active (appended f active.words) := by
  simp only [stacked, ForkExecution.reclaim_words, List.drop_left]

def runFrame (slots : Nat) (f : Frame) (active : Lane) : Lane :=
  if ephemeral f.action && decide (f.wires ≤ slots) then
    complete f active (temporary f slots)
  else
    stacked f active

theorem keep_parent (f : Frame) (active : Lane) (calls slots : Nat)
    (waits : f.action = .retain calls) :
    (runFrame slots f active).words = active.words ++ appended f active.words ∧
      (runFrame slots f active).stack.length = active.stack.length + 1 ∧
      (runFrame slots f active).used = active.used := by
  simp [runFrame, waits, ephemeral, stacked_eq, complete]

theorem storage_eq (f : Frame) (active : Lane) (slots : Nat) :
    runFrame slots f active = stacked f active := by
  unfold runFrame
  split
  · rename_i useLocal
    have small : f.wires ≤ slots := of_decide_eq_true (Bool.and_eq_true_iff.mp useLocal).2
    rw [(exact_slice f active.words slots small).1, stacked_eq]
  · rfl

/-- The first failed test decides whether to yield or report exhaustion.
No transient storage becomes live before the debit succeeds. -/
def step (storage : Frame → Lane → Lane) (f : Frame) (l : Lane) : Outcome :=
  if l.credit < f.charge then .paused l
  else if l.capacity - l.used < f.nodes then .space
  else .ready (storage f (admit f l))

theorem yield_first (storage : Frame → Lane → Lane) (f : Frame) (l : Lane)
    (short : l.credit < f.charge) : step storage f l = .paused l := by
  simp [step, short]

theorem node_error (storage : Frame → Lane → Lane) (f : Frame) (l : Lane)
    (canPay : f.charge ≤ l.credit) (short : l.capacity - l.used < f.nodes) :
    step storage f l = .space := by
  simp [step, Nat.not_lt.mpr canPay, short]

theorem step_eq (slots : Nat) (f : Frame) (l : Lane) :
    step (runFrame slots) f l = step stacked f l := by
  simp only [step, storage_eq]

theorem selected_step (enable : Bool) (slots : Nat) (f : Frame) (l : Lane) :
    step (if enable then runFrame slots else stacked) f l = step stacked f l := by
  cases enable
  · rfl
  · exact step_eq slots f l

/-- The context can pick a frame, refill credits, join results, terminate
or propagate errors. Its next decision can depend on the entire state. -/
inductive Request (σ : Type) where
  | activate (frame : Frame) (lane : Lane) (resume : Outcome → σ)
  | other (state : σ)

def schedule {σ : Type} (next : σ → Request σ) (store : Frame → Lane → Lane) :
    Nat → σ → σ
  | 0, state => state
  | n+1, state =>
      let after := match next state with
        | .activate frame lane resume => resume (step store frame lane)
        | .other s => s
      schedule next store n after

theorem every_prefix {σ : Type} (next : σ → Request σ) (slots n : Nat) (state : σ) :
    schedule next (runFrame slots) n state = schedule next stacked n state := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih => simp only [schedule, step_eq, ih]

theorem payload_bound (workers : Nat) (team : workers ≤ 16) :
    workers * (32 * 4) ≤ 2048 := by omega

#print axioms exact_slice
#print axioms exact_charge
#print axioms retained_bound
#print axioms root_answer
#print axioms leaf_slot
#print axioms forwarded
#print axioms keep_parent
#print axioms storage_eq
#print axioms yield_first
#print axioms node_error
#print axioms step_eq
#print axioms selected_step
#print axioms every_prefix
#print axioms payload_bound
end Sator.TransientFrames
