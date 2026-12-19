import Std

/-!
A call site chooses one child before expansion. Joins consume the
children's results in call-site order, even when their slots were
allocated in another order. The specification is partial so a finite
traversal cannot return a made-up answer at the depth limit.
-/
namespace Sator.RecursiveGpu

abbrev Word := BitVec 32

variable {Q : Type}

structure Plan (Q : Type) where
  children : Q → List Q
  finish : Q → List Word → Word
  interactions : Q → Nat

structure Answer where
  word : Word
  ticks : Nat
deriving DecidableEq

def total (xs : List Answer) : Nat := (xs.map Answer.ticks).sum

def settle (p : Plan Q) (q : Q) (xs : List Answer) : Answer :=
  ⟨p.finish q (xs.map Answer.word), p.interactions q + total xs⟩

def gather (f : Q → Option Answer) : List Q → Option (List Answer)
  | [] => some []
  | x :: xs => do
    let a ← f x
    let as ← gather f xs
    return a :: as

def serial (p : Plan Q) : Nat → Q → Option Answer
  | 0, _ => none
  | n+1, q => (gather (serial p n) (p.children q)).map (settle p q)

/-- The cut can be made at any layer. A leaf can settle immediately. -/
def layered (p : Plan Q) (frontier : Q → Option Answer) : Nat → Q → Option Answer
  | 0, q => frontier q
  | n+1, q => (gather (layered p frontier n) (p.children q)).map (settle p q)

theorem cut_exact (p : Plan Q) (subtree depth : Nat) :
    layered p (serial p subtree) depth = serial p (subtree + depth) := by
  induction depth with
  | zero => funext q; rfl
  | succ d ih =>
    funext q
    rw [layered, ih]
    rfl

theorem gather_cons {f : Q → Option Answer} {q : Q} {qs : List Q} {ys : List Answer}
    (ok : gather f (q :: qs) = some ys) :
    ∃ x xs, f q = some x ∧ gather f qs = some xs ∧ ys = x :: xs := by
  cases h : f q with
  | none => simp [gather, h] at ok
  | some x =>
    cases hs : gather f qs with
    | none => simp [gather, h, hs] at ok
    | some xs => simp [gather, h, hs] at ok; exact ⟨x, xs, rfl, rfl, ok.symm⟩

theorem gather_mono {f g : Q → Option Answer}
    (larger : ∀ q a, f q = some a → g q = some a)
    {qs : List Q} {xs : List Answer} (ok : gather f qs = some xs) :
    gather g qs = some xs := by
  induction qs generalizing xs with
  | nil => exact ok
  | cons q qs ih =>
    obtain ⟨x, ys, h, t, rfl⟩ := gather_cons ok
    simp [gather, larger _ _ h, ih t]

theorem serial_stable (p : Plan Q) {n m : Nat} (enough : n ≤ m) {q : Q} {a : Answer}
    (ok : serial p n q = some a) : serial p m q = some a := by
  induction n generalizing m q a with
  | zero => simp [serial] at ok
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases h : gather (serial p n) (p.children q) with
      | none => simp [serial, h] at ok
      | some xs =>
        have completed := gather_mono (g := serial p m) (fun _ _ h => ih (by omega) h) h
        simpa only [serial, h, completed] using ok

theorem same_answer (p : Plan Q) {q : Q} {base d n : Nat} {a b : Answer}
    (gpu : layered p (serial p base) d q = some a)
    (reference : serial p n q = some b) : a = b := by
  rw [cut_exact] at gpu
  rcases Nat.le_total (base+d) n with h | h
  · exact Option.some.inj ((serial_stable p h gpu).symm.trans reference)
  · exact Option.some.inj (gpu.symm.trans (serial_stable p h reference))

theorem child_failure (f : Q → Option Answer) (q : Q) (rest : List Q) (bad : f q = none) :
    gather f (q :: rest) = none := by simp [gather, bad]

theorem selected_child (f : Q → Option Answer) (yes no : Q) (guard : Bool) :
    gather f [if guard then yes else no] =
      (if guard then f yes else f no).map (fun a => [a]) := by
  cases guard <;> simp only [Bool.false_eq_true, ite_false, ite_true, gather]
  · cases f no <;> rfl
  · cases f yes <;> rfl

/-! An explicit work stack. An enter pushes the children and one return
    continuation. A leave reads just the ordered child slice. -/
inductive Task (Q : Type) where
  | enter (q : Q)
  | leave (q : Q)

inductive Run (p : Plan Q) :
    List (Task Q) → List Answer → List (Task Q) → List Answer → Nat → Prop where
  | idle {todo done} : Run p todo done todo done 0
  | chain {t u v a b c m n} :
    Run p t a u b m → Run p u b v c n → Run p t a v c (m+n)
  | descend {q todo done} :
    Run p (.enter q :: todo) done
      ((p.children q).map Task.enter ++ .leave q :: todo) done (p.interactions q)
  | ascend {q todo done xs} (full : xs.length = (p.children q).length) :
    Run p (.leave q :: todo) (xs.reverse ++ done) todo (settle p q xs :: done) 0

theorem gather_stack (p : Plan Q) {f : Q → Option Answer}
    (one : ∀ q x, f q = some x → ∀ todo done,
      Run p (.enter q :: todo) done todo (x :: done) x.ticks)
    {qs : List Q} {xs : List Answer} (ok : gather f qs = some xs)
    (todo : List (Task Q)) (done : List Answer) :
    xs.length = qs.length ∧
    Run p (qs.map Task.enter ++ todo) done todo (xs.reverse ++ done) (total xs) := by
  induction qs generalizing xs done with
  | nil =>
    simp [gather] at ok
    subst xs
    exact ⟨rfl, .idle⟩
  | cons q qs ih =>
    obtain ⟨x, ys, h, t, rfl⟩ := gather_cons ok
    obtain ⟨len, rest⟩ := ih t (x :: done)
    have start := one _ _ h (qs.map Task.enter ++ todo) done
    exact ⟨by simp [len], by simpa [total, List.append_assoc] using Run.chain start rest⟩

theorem stack_exact (p : Plan Q) {n : Nat} {q : Q} {a : Answer}
    (ok : serial p n q = some a) (todo : List (Task Q)) (done : List Answer) :
    Run p (.enter q :: todo) done todo (a :: done) a.ticks := by
  induction n generalizing q a todo done with
  | zero => simp [serial] at ok
  | succ n ih =>
    cases h : gather (serial p n) (p.children q) with
    | none => simp [serial, h] at ok
    | some xs =>
      simp only [serial, h, Option.map_some, Option.some.injEq] at ok
      subst a
      obtain ⟨len, children⟩ := gather_stack p (fun _ _ h => ih h) h (.leave q :: todo) done
      have pop := Run.ascend (p := p) (q := q) (todo := todo) (done := done) len
      exact Run.chain .descend (Run.chain children pop)

/-- The frames keep the next sibling number instead of pushing all
    pending siblings into a separate work array. -/
def continuation (kids : List Q) (pc : Nat) (parent : Q) :=
  (kids.drop pc).map Task.enter ++ [Task.leave parent]

theorem counter_step (before after : List Q) (q parent : Q) :
    continuation (before ++ q :: after) before.length parent =
      Task.enter q :: continuation (before ++ q :: after) (before.length+1) parent := by
  simp [continuation, List.drop_add_one_eq_tail_drop]

theorem counter_done (kids : List Q) (parent : Q) :
    continuation kids kids.length parent = [Task.leave parent] := by
  simp [continuation]

theorem return_index {site arity : Nat} (in_range : site < arity) :
    (site+1) - 1 = site ∧ site+1 ≤ arity := by omega

/-! Physical placement. Reservations linearize in arbitrary order. -/
theorem ordered_slice {α : Type} (mem : Nat → α) (offset : Nat) (xs : List α)
    (writes : ∀ i, (h : i < xs.length) → mem (offset + i) = xs[i]) :
    (List.range xs.length).map (fun i => mem (offset+i)) = xs := by
  apply List.ext_getElem
  · simp
  · intro i _ h
    simpa using writes i h

theorem ordered_join (p : Plan Q) (q : Q) (mem : Nat → Answer) (offset : Nat)
    (xs : List Answer) (writes : ∀ i, (h : i < xs.length) → mem (offset+i) = xs[i]) :
    settle p q ((List.range xs.length).map (fun i => mem (offset+i))) = settle p q xs := by
  rw [ordered_slice mem offset xs writes]

theorem fresh_children (base count capacity i : Nat) (ok : base + count ≤ capacity)
    (child : i < count) : base ≤ base+i ∧ base+i < capacity := by omega

theorem distinct_ranges {a size b i j : Nat} (first : a+size ≤ b) (slot : i < size) :
    a+i ≠ b+j := by omega

theorem plane_index {field fields lane width : Nat} (row : field < fields)
    (col : lane < width) : field*width + lane < fields*width := by
  have h := Nat.mul_le_mul_right width row
  rw [Nat.succ_mul] at h
  omega

theorem lane_isolation {d e i j n : Nat} (x : i < n) (y : j < n)
    (same : d*n+i = e*n+j) : d=e ∧ i=j := by
  have step : ∀ a b, a < b → a*n+n ≤ b*n := by
    intro a b lt
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right n lt
  rcases Nat.lt_trichotomy d e with l | eq | g
  · have := step d e l; omega
  · exact ⟨eq, by subst d; omega⟩
  · have := step e d g; omega

theorem stack_offset {depth slots lane width fields row : Nat}
    (d : depth < slots) (i : lane < width) (field : row < fields)
    (bytes : 4*(fields*(slots*width)) ≤ 67108864) :
    4*(row*(slots*width)+(depth*width+lane))+3 < 67108864 := by
  have := plane_index field (plane_index d i)
  omega

theorem split_nodes (limit retained lanes : Nat) (headroom : retained ≤ limit) :
    retained + ((limit-retained)/lanes)*lanes ≤ limit := by
  have := Nat.div_mul_le_self (limit-retained) lanes
  omega

theorem path_charge {used charge credit : Nat} (ok : used+charge ≤ credit) :
    used ≤ credit ∧ (used+charge)-charge = used := by omega

theorem current_slot {start retained count limit lane depth charge : Nat}
    (previous : start ≤ retained) (free : retained ≤ limit)
    (path : depth < charge) (paid : charge ≤ (limit-retained)/count)
    (active : lane < count) :
    start + depth*count + lane < limit := by
  have enough := split_nodes limit retained count free
  have slot := plane_index (Nat.lt_of_lt_of_le path paid) active
  omega

theorem opened_layer {maxKids maxNodes count used limit : Nat} (pos : 1 ≤ maxNodes)
    (enough : used + maxNodes*count + 24*maxNodes*(count*maxKids) ≤ limit)
    (start : Nat) (frames : start ≤ used) :
    start+count+count*maxKids ≤ limit := by
  have x : 1*count ≤ maxNodes*count := Nat.mul_le_mul_right _ pos
  have y : 1*(count*maxKids) ≤ 24*maxNodes*(count*maxKids) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem buffer_capacity {limit width : Nat} (cap : limit ≤ 65536) (row : width ≤ 35) :
    4 * (width*limit) ≤ 67108864 := by
  have := Nat.mul_le_mul row cap
  omega

theorem stop_expansion {lanes kids : Nat} (not_done : lanes < 512) (arity : kids ≤ 16) :
    lanes * kids ≤ 8192 := by
  have := Nat.mul_le_mul (Nat.le_of_lt not_done) arity
  omega

theorem counter_bound {initial lanes : Nat} (paid : initial ≤ 67108864)
    (width : lanes ≤ 8192) : initial + lanes*65536 < 2^32 := by omega

def debit : List Nat → Nat → Option Nat
  | [], budget => some budget
  | cost :: rest, budget =>
    if cost ≤ budget then debit rest (budget-cost) else none

theorem debits_exact {costs : List Nat} {budget left : Nat} :
    debit costs budget = some left ↔ costs.sum + left = budget := by
  induction costs generalizing budget with
  | nil => simp [debit, eq_comm]
  | cons c cs ih =>
    rw [debit, List.sum_cons]
    split
    · rw [ih]; omega
    · simp; omega

theorem any_order {a b : List Nat} (perm : a.Perm b) (budget left : Nat) :
    debit a budget = some left ↔ debit b budget = some left := by
  have eq : a.sum = b.sum := by
    induction perm with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp only [List.sum_cons]; omega
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [debits_exact, debits_exact, eq]

theorem includes_output {costs : List Nat} {budget left : Nat}
    (ok : debit (1 :: costs) budget = some left) : costs.sum + 1 ≤ budget := by
  rw [debits_exact, List.sum_cons] at ok
  omega

#print axioms cut_exact
#print axioms same_answer
#print axioms child_failure
#print axioms selected_child
#print axioms stack_exact
#print axioms counter_step
#print axioms counter_done
#print axioms return_index
#print axioms ordered_slice
#print axioms ordered_join
#print axioms fresh_children
#print axioms distinct_ranges
#print axioms plane_index
#print axioms lane_isolation
#print axioms stack_offset
#print axioms split_nodes
#print axioms path_charge
#print axioms current_slot
#print axioms opened_layer
#print axioms buffer_capacity
#print axioms stop_expansion
#print axioms counter_bound
#print axioms debits_exact
#print axioms any_order
#print axioms includes_output
end Sator.RecursiveGpu
