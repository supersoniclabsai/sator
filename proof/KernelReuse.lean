import Kernel

/-! Reusing an owned U32 vector at a CPU loop boundary. Model the
    contents, expression effects, owner and idle capacity separately. -/
namespace Sator.KernelReuse
open Kernel

variable {ε σ α : Type}

/-- Stop on the first error in an ordered sequence of lane evaluations. -/
def generate (f : Nat → Except ε Word) : List Nat → Except ε (List Word)
  | [] => .ok []
  | i :: is =>
      match f i with
      | .error e => .error e
      | .ok x => (generate f is).map (x :: ·)

/-- At a hit, write exactly one output per lane. Length mismatch is a
    separate allocation path. A partial result never escapes a failed map. -/
def fill (f : Nat → Except ε Word) : List Nat → List Word → Except ε (List Word)
  | [], _ => .ok []
  | i :: is, [] => generate f (i :: is)
  | i :: is, _ :: old =>
      match f i with
      | .error e => .error e
      | .ok x => (fill f is old).map (x :: ·)

theorem overwrite (f : Nat → Except ε Word) (is : List Nat) (old : List Word)
    (shape : is.length = old.length) :
    fill f is old = generate f is := by
  induction is generalizing old with
  | nil => rfl
  | cons i is ih =>
    cases old with
    | nil => simp at shape
    | cons _ tail =>
      rw [generate, fill, ih tail (by simpa using shape)]

def selectMap (f : Nat → Except ε Word) (is : List Nat) (old : List Word) :=
  if is.length = old.length then fill f is old else generate f is

theorem map_exact (f : Nat → Except ε Word) (is : List Nat) (old : List Word) :
    selectMap f is old = generate f is := by
  unfold selectMap
  split
  · exact overwrite _ _ _ ‹_›
  · rfl

theorem no_partial (f : Nat → Except ε Word) (is : List Nat) (old : List Word)
    (e : ε) (failure : generate f is = .error e) : selectMap f is old = .error e := by
  rw [map_exact, failure]

abbrev Eval (σ ε α : Type) := σ → Except ε α × σ

/-- Count then captures. Dispatch only after both evaluations succeed.
    This preserves effects even when an expression fails. -/
def dispatch (count : Eval σ ε Nat) (args : Eval σ ε α)
    (work : α → Nat → Except ε Word)
    (run : (Nat → Except ε Word) → List Nat → Except ε (List Word)) :
    Eval σ ε (List Word) := fun s =>
  match count s with
  | (.error e, t) => (.error e, t)
  | (.ok n, t) =>
    match args t with
    | (.error e, u) => (.error e, u)
    | (.ok a, u) => (run (work a) (List.range n), u)

theorem capture_order (count : Eval σ ε Nat) (args : Eval σ ε α)
    (work : α → Nat → Except ε Word) (old : List Word) :
    dispatch count args work (fun f is => selectMap f is old) =
    dispatch count args work generate := by
  have eq : (fun f is => @selectMap ε f is old) = generate := by
    funext f is
    exact map_exact f is old
  rw [eq]

theorem all_words (f : Nat → Word) (is : List Nat) :
    generate (ε := ε) (fun i => .ok (f i)) is = .ok (is.map f) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [generate, ih]
    rfl

/-- Each disjoint chunk has its own old contents. The input partition is
    given by the same checked scheduler as the allocating map. -/
theorem joined (n : Nat) (f : Nat → Word) (chunks : List (List Nat × List Word))
    (complete : (chunks.map Prod.fst).flatten = List.range n) :
    (chunks.map (fun c =>
      selectMap (ε := ε) (fun i => .ok (f i)) c.1 c.2)) =
      ((chunks.map Prod.fst).map (fun is => Except.ok (is.map f))) ∧
    ((chunks.map Prod.fst).map (List.map f)).flatten = (List.range n).map f := by
  constructor
  · simp only [List.map_map, Function.comp_def, map_exact, all_words]
  · rw [map_chunks, complete]

/-- A name remains owned throughout element updates and reborrows.
    Assigning a replacement, swapping ownership or leaving the block
    disqualifies this scope. -/
inductive Action where
  | use
  | replace (other : Nat)
  | exchange (left right : Nat)
  | leave

def permits (v : Nat) : Action → Bool
  | .use => true
  | .replace x => v != x
  | .exchange x y => v != x && v != y
  | .leave => false

abbrev Owners := Nat → Option Nat

def applyAction (a : Action) (s : Owners) : Owners :=
  match a with
  | .use => s
  | .replace x => fun i => if i = x then none else s i
  | .exchange x y => fun i => if i = x then s y else if i = y then s x else s i
  | .leave => fun _ => none

theorem stable (v : Nat) (as : List Action) (s : Owners)
    (allowed : as.all (permits v)) :
    (as.foldl (fun t a => applyAction a t) s) v = s v := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    rw [List.all_cons, Bool.and_eq_true] at allowed
    rw [List.foldl_cons, ih _ allowed.2]
    have ok := allowed.1
    cases a <;> simp [permits] at ok <;> simp [applyAction, *]

def minWords := 16384
def maxWords := 16777216

def reserve (used capacity : Nat) (won : Bool) : Nat :=
  if minWords ≤ capacity ∧ capacity ≤ maxWords ∧ used ≤ maxWords - capacity ∧ won then
    used + capacity
  else used

theorem capped (used capacity : Nat) (won : Bool) (within : used ≤ maxWords) :
    reserve used capacity won ≤ maxWords ∧
    4 * reserve used capacity won ≤ 67108864 := by
  unfold reserve
  split <;> unfold maxWords at * <;> omega

theorem rejected (used capacity : Nat) (won : Bool)
    (skip : capacity < minWords ∨ maxWords < capacity ∨
      maxWords < used+capacity ∨ won = false) : reserve used capacity won = used := by
  unfold reserve
  split <;> grind

/-- An idle slot owns its entire capacity. Taking the vector clears the slot
    and pays that charge back exactly once. The same accounting applies to drop. -/
theorem release (other cap : Nat) (bound : other + cap ≤ maxWords) :
    cap ≤ other + cap ∧ other + cap - cap = other ∧ other ≤ maxWords := by omega

theorem accounting (slots : List Nat) (cap : Nat) (won : Bool)
    (bound : slots.sum ≤ maxWords) :
    let next := if minWords ≤ cap ∧ cap ≤ maxWords ∧ slots.sum ≤ maxWords-cap ∧ won
      then cap :: slots else slots
    next.sum = reserve slots.sum cap won ∧ next.sum ≤ maxWords := by
  have safe := (capped slots.sum cap won bound).1
  dsimp only
  unfold reserve at *
  split <;> simp_all [Nat.add_comm]

#print axioms overwrite
#print axioms map_exact
#print axioms no_partial
#print axioms capture_order
#print axioms all_words
#print axioms joined
#print axioms stable
#print axioms capped
#print axioms rejected
#print axioms release
#print axioms accounting

end Sator.KernelReuse
