import Std
namespace Sator.KernelHir

inductive Access where
  | owned | shared | exclusive
  deriving DecidableEq

structure Loan where
  name : Nat
  write : Bool

def Compatible (a b : Loan) := a.name = b.name → a.write = false ∧ b.write = false

def Admission (access : Access) (parallel : Bool) (l : Loan) : Prop :=
  (l.write = true → access ≠ .shared) ∧
  (parallel = true → l.write = false ∧ access ≠ .exclusive)

def Accepted (active : List Loan) (access : Access) (parallel : Bool) (l : Loan) :=
  Admission access parallel l ∧ ∀ held ∈ active, Compatible l held

theorem loan_preserves {active : List Loan} {l : Loan} {mode : Access} {par : Bool}
    (safe : active.Pairwise Compatible) (ok : Accepted active mode par l) :
    (l :: active).Pairwise Compatible := List.pairwise_cons.mpr ⟨ok.2, safe⟩

theorem exclusive_fresh {active : List Loan} {l : Loan} {mode : Access} {par : Bool}
    (ok : Accepted active mode par l) (write : l.write = true) :
    mode ≠ .shared ∧ ∀ held ∈ active, l.name ≠ held.name := by
  refine ⟨ok.1.1 write, ?_⟩
  intro held member eq
  have rw := (ok.2 held member eq).1
  simp [rw] at write

theorem shared_reads {active : List Loan} {l : Loan} {mode : Access}
    (ok : Accepted active mode true l) :
    l.write = false ∧ mode ≠ .exclusive ∧
    ∀ held ∈ active, l.name = held.name → held.write = false :=
  ⟨(ok.1.2 rfl).1, (ok.1.2 rfl).2, fun held h eq => (ok.2 held h eq).2⟩

theorem end_call (old current : List Loan) :
    (current ++ old).drop current.length = old := by simp

abbrev Env (α : Type) := Nat → Option α
def withBindings (outer : Env α) (locals : List (Nat × α)) : Env α :=
  fun i => (locals.lookup i).or (outer i)

def assign (Γ : Env α) (i : Nat) (t : α) [DecidableEq α] : Option (Env α) :=
  if Γ i = none ∨ Γ i = some t then some (withBindings Γ [(i,t)]) else none

theorem assignment [DecidableEq α] {Γ Δ : Env α} {i : Nat} {t : α}
    (ok : assign Γ i t = some Δ) :
    Δ i = some t ∧ (∀ j u, Γ j = some u → Δ j = some u) := by
  unfold assign at ok
  split at ok
  · rename_i legal
    cases ok
    refine ⟨by simp [withBindings], ?_⟩
    intro j u existing
    by_cases same : i = j
    · subst j
      simp [existing] at legal
      simp [withBindings, legal]
    · have diff : (j == i) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      simp [withBindings, List.lookup, diff, existing]
  · contradiction

theorem scope_exit {Γ : Env α} {name : Nat} {v : α} (missing : Γ name = none) :
    withBindings Γ [(name, v)] name = some v ∧ Γ name = none :=
  ⟨by simp [withBindings], missing⟩

namespace Index
variable {σ ε ρ α : Type}

/-- Failures keep the effects of all expressions already evaluated. -/
abbrev Eval (σ ε α : Type) := σ → Except ε α × σ
abbrev Probe (ρ ε : Type) := ρ → Nat → Except ε ρ

/-- Direct traversal checks a row before evaluating the next index. -/
def walk (probe : Probe ρ ε) (finish : ρ → Eval σ ε Unit) :
    ρ → List (Eval σ ε Nat) → Eval σ ε Unit
  | row, [], s => finish row s
  | row, f :: rest, s =>
    match f s with
    | (.error e, t) => (.error e, t)
    | (.ok i, t) =>
      match probe row i with
      | .error e => (.error e, t)
      | .ok child => walk probe finish child rest t

/-- A shared probe validates each prefix. The continuation receives just
    the cached indices, so the shared borrows can end before the write. -/
def stage (probe : Probe ρ ε) :
    ρ → List (Eval σ ε Nat) → (List Nat → Eval σ ε Unit) → Eval σ ε Unit
  | _, [], finish, s => finish [] s
  | row, f :: rest, finish, s =>
    match f s with
    | (.error e, t) => (.error e, t)
    | (.ok i, t) =>
      match probe row i with
      | .error e => (.error e, t)
      | .ok child => stage probe child rest (fun tail => finish (i :: tail)) t

def replay (probe : Probe ρ ε) : ρ → List Nat → Except ε ρ
  | row, [] => .ok row
  | row, i :: rest =>
    match probe row i with
    | .error e => .error e
    | .ok child => replay probe child rest

theorem staging (probe : Probe ρ ε) (finish : ρ → Eval σ ε Unit)
    (row : ρ) (path : List (Eval σ ε Nat)) (run : List Nat → Eval σ ε Unit)
    (same : ∀ is child, replay probe row is = .ok child → run is = finish child) :
    stage probe row path run = walk probe finish row path := by
  induction path generalizing row run with
  | nil => exact same [] row rfl
  | cons f rest ih =>
    funext s
    simp only [stage, walk]
    cases h : f s with
    | mk r t =>
      cases r with
      | error e => rfl
      | ok i =>
        simp only
        cases h' : probe row i with
        | error e => rfl
        | ok child =>
          apply congrFun (ih child (fun is => run (i :: is)) ?_) t
          intro is next nextOk
          exact same (i :: is) next (by simp only [replay, h', nextOk])

/-- The target snapshot is taken after the RHS. Remaining index expressions
    cannot mutate that target. The final write performs its own bounds check. -/
theorem delayed_write (probe : Probe ρ ε) (root : σ → ρ) (rhs : Eval σ ε α)
    (path : List (Eval σ ε Nat)) (last : Eval σ ε Nat)
    (put : ρ → Nat → α → Eval σ ε Unit) (s : σ) :
    (match rhs s with
    | (.error e, t) => ((Except.error e : Except ε Unit), t)
    | (.ok v, t) =>
      stage probe (root t) path (fun is u =>
        match last u with
        | (.error e, w) => (.error e, w)
        | (.ok i, w) =>
          match replay probe (root t) is with
          | .error e => (.error e, w)
          | .ok row => put row i v w) t) =
    (match rhs s with
    | (.error e, t) => (.error e, t)
    | (.ok v, t) =>
      walk probe (fun row u =>
        match last u with
        | (.error e, w) => (.error e, w)
        | (.ok i, w) => put row i v w) (root t) path t) := by
  cases h : rhs s with
  | mk r t =>
    cases r with
    | error e => rfl
    | ok v =>
      simp only
      refine congrFun (staging probe _ (root t) path _ ?_) t
      intro is row ok
      funext u
      simp only [ok]

#print axioms staging
#print axioms delayed_write
end Index

#print axioms loan_preserves
#print axioms exclusive_fresh
#print axioms shared_reads
#print axioms end_call
#print axioms assignment
#print axioms scope_exit
end Sator.KernelHir
