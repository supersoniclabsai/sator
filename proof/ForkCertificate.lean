import Fork

/-! Replay a concrete partition of a checked, single-assignment template.
    The value function is arbitrary. This certificate checks scheduling
    for all interpretations of the operations that respect their wires. -/

namespace Sator.ForkCertificate
open Sator.Fork

inductive Phase where
  | setup | spawn | join
deriving DecidableEq

structure Item where
  phase : Phase
  opcode : Nat
  operands : List Nat
  reads : List Nat
  writes : List Nat
deriving DecidableEq

def clean (a b : Item) : Prop :=
  (∀ i ∈ a.reads, i ∉ b.writes) ∧
  (∀ i ∈ b.reads, i ∉ a.writes) ∧
  (∀ i ∈ a.writes, i ∉ b.writes)

instance (a b : Item) : Decidable (clean a b) := by unfold clean; infer_instance

theorem clean_symm {a b : Item} (h : clean a b) : clean b a :=
  ⟨h.2.1, h.1, fun i hi ha => h.2.2 i ha hi⟩

def crossing : Phase → Phase → Bool
  | .setup, _ | _, .join => false
  | _, _ => true

def compatible (a b : Item) : Prop :=
  crossing a.phase b.phase = true → clean a b

instance (a b : Item) : Decidable (compatible a b) := by unfold compatible; infer_instance

def phase (p : Phase) (xs : List Item) := xs.filter fun x => decide (x.phase = p)

def accepted (body init calls last : List Item) : Prop :=
  body.Pairwise compatible ∧ phase .setup body = init ∧
  phase .spawn body = calls ∧ phase .join body = last

instance (a b c d : List Item) : Decidable (accepted a b c d) := by
  unfold accepted; infer_instance

variable {α : Type}
abbrev Model (α : Type) := Nat → List Nat → List α → Nat → α

def act (f : Model α) (x : Item) : Fork.Task α :=
  ⟨x.reads, x.writes, f x.opcode x.operands⟩

def run (f : Model α) (xs : List Item) (s : Store α) : Store α :=
  finish (xs.map (act f)) s

@[simp] theorem empty (f : Model α) (s : Store α) : run f [] s = s := rfl

@[simp] theorem next (f : Model α) (a : Item) (xs : List Item) (s : Store α) :
    run f (a :: xs) s = run f xs (execute (act f a) s) := rfl

theorem passes (f : Model α) (x : Item) (xs : List Item) (s : Store α)
    (ok : ∀ y ∈ xs, clean x y) :
    run f xs (execute (act f x) s) = execute (act f x) (run f xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons y ys ih =>
    have h : Independent (act f x) (act f y) := ok y (by simp)
    rw [next, next, ← swap _ _ _ h]
    exact ih _ (fun a ha => ok a (List.mem_cons_of_mem _ ha))

theorem across (f : Model α) (x : Item) (xs : List Item) (s : Store α) (p : Phase)
    (before : ∀ y ∈ xs, compatible x y)
    (move : crossing x.phase p = true) :
    run f (phase p xs) (execute (act f x) s) =
      execute (act f x) (run f (phase p xs) s) := by
  apply passes
  intro y hy
  simp only [phase, List.mem_filter, decide_eq_true_eq] at hy
  apply before y hy.1
  rwa [hy.2]

theorem split (f : Model α) (xs : List Item) (s : Store α)
    (ready : xs.Pairwise compatible) :
    run f xs s = run f (phase .join xs) (run f (phase .spawn xs) (run f (phase .setup xs) s)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨h, t⟩ := List.pairwise_cons.mp ready
    rw [next, ih _ t]
    cases hp : a.phase with
    | setup => simp [phase, hp]
    | spawn =>
      rw [across f a xs s .setup h (by rw [hp]; rfl)]
      simp [phase, hp]
    | join =>
      rw [across f a xs s .setup h (by rw [hp]; rfl),
        across f a xs _ .spawn h (by rw [hp]; rfl)]
      simp [phase, hp]

theorem any_order (f : Model α) {xs ys : List Item} (perm : xs.Perm ys)
    (ind : xs.Pairwise clean) (s : Store α) : run f xs s = run f ys s := by
  induction perm generalizing s with
  | nil => rfl
  | cons a _ ih =>
    rw [next, next]
    exact ih (List.pairwise_cons.mp ind).2 _
  | swap a b xs =>
    have pair : Independent (act f b) (act f a) :=
      (List.pairwise_cons.mp ind).1 a (by simp)
    rw [next, next, next, next, ← swap _ _ _ pair]
  | trans h _ left right =>
    exact (left ind s).trans (right (ind.perm h clean_symm) s)

def Correct (body init calls last : List Item) : Prop :=
  ∀ (τ : Type) (f : Model τ) (s : Store τ) (completed : List Item),
    calls.Perm completed →
    run f last (run f completed (run f init s)) = run f body s

theorem sound {body init calls last : List Item} (h : accepted body init calls last) :
    Correct body init calls last := by
  obtain ⟨ready, rfl, rfl, rfl⟩ := h
  have ind : (phase .spawn body).Pairwise clean := by
    unfold phase
    rw [List.pairwise_filter]
    apply ready.imp
    intro x y good hx hy
    apply good
    simp at hx hy
    rw [hx, hy]
    rfl
  intro τ f s completed perm
  rw [← any_order f perm ind, split f body s ready]

#print axioms passes
#print axioms split
#print axioms any_order
#print axioms sound

end Sator.ForkCertificate
