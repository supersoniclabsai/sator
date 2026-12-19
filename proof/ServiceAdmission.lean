import Std

/-! Admission to the HTTP worker channel. Each accepted socket is assigned
    a distinct sequence index on successful handoff to the queue. -/
namespace Sator.ServiceAdmission

inductive Lifetime where
  | process
  | cancellable

def capacity (workers : Nat) : Lifetime → Nat
  | .process => max workers 32
  | .cancellable => workers

theorem limits (mode : Lifetime) {workers : Nat} (lo : 1 ≤ workers) (hi : workers ≤ 64) :
    1 ≤ capacity workers mode ∧ workers ≤ capacity workers mode ∧
      workers + capacity workers mode + 1 ≤ 129 := by
  cases mode <;> simp only [capacity] <;> omega

theorem pending_burst (workers : Nat) : 32 ≤ capacity workers .process := Nat.le_max_right _ _

structure Queue where
  claimed : Nat
  next : Nat
  waiting : List Nat

def Valid (q : Queue) (cap : Nat) : Prop :=
  q.waiting = List.range' q.claimed q.waiting.length ∧
  q.next = q.claimed + q.waiting.length ∧ q.waiting.length ≤ cap

def push (cap : Nat) (q : Queue) : Option Queue :=
  if q.waiting.length < cap then
    some {q with next := q.next + 1, waiting := q.waiting ++ [q.next]}
  else none

def take (q : Queue) : Option (Nat × Queue) :=
  match q.waiting with
  | [] => none
  | x :: xs => some (x, {q with claimed := q.claimed + 1, waiting := xs})

theorem initial (cap : Nat) : Valid ⟨0, 0, []⟩ cap := by simp [Valid]

variable {cap : Nat} {q t : Queue}

theorem full (h : Valid q cap) : push cap q = none ↔ q.waiting.length = cap := by
  have := h.2.2
  simp [push]
  omega

theorem enqueue (h : Valid q cap) (ok : push cap q = some t) :
    Valid t cap ∧ t.waiting = q.waiting ++ [q.next] ∧ t.claimed = q.claimed ∧
    t.next = q.next + 1 := by
  unfold push at ok
  split at ok
  · rename_i space
    cases ok
    obtain ⟨order, endAt, _⟩ := h
    refine ⟨⟨?_,?_,?_⟩, rfl, rfl, rfl⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      exact (congrArg (fun l => l ++ [q.next]) order).trans (by
        rw [endAt]
        exact List.range'_append_1 (m := q.waiting.length) (n := 1))
    · simp [endAt, Nat.add_assoc]
    · simpa using (show q.waiting.length + 1 ≤ cap from space)
  · contradiction

theorem dequeue {id : Nat} (h : Valid q cap) (ok : take q = some (id, t)) :
    Valid t cap ∧ id = q.claimed ∧ t.claimed = id + 1 ∧
      t.next = q.next ∧ q.waiting = id :: t.waiting := by
  obtain ⟨order, endAt, room⟩ := h
  cases q with
  | mk a b ws =>
    cases ws with
    | nil => contradiction
    | cons i xs =>
      cases ok
      simp only [List.length_cons, List.range'_succ, List.cons.injEq] at order
      obtain ⟨rfl, tail⟩ := order
      refine ⟨⟨tail, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
      · simp only [List.length_cons] at endAt
        dsimp
        omega
      · simp only [List.length_cons] at room
        dsimp
        omega

theorem pending_once (h : Valid q cap) :
    q.waiting.Nodup ∧ (∀ id, id ∈ q.waiting ↔ q.claimed ≤ id ∧ id < q.next) := by
  obtain ⟨order, endAt, _⟩ := h
  exact ⟨order.symm ▸ List.nodup_range', by
    intro id
    rw [order, List.mem_range'_1, endAt]⟩

def close (q : Queue) := ({ claimed := q.next, next := q.next, waiting := [] } : Queue)

theorem stop (h : Valid q cap) : Valid (close q) cap ∧ take (close q) = none ∧
    (close q).claimed = q.claimed + q.waiting.length := by
  simp [Valid, close, take, h.2.1]

#print axioms limits
#print axioms full
#print axioms enqueue
#print axioms dequeue
#print axioms pending_once
#print axioms stop
end Sator.ServiceAdmission
