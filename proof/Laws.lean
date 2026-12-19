import Core

/-! Closed finite-word contracts. A verdict covers the unoptimized checked
    schedule. A separate equality justifies using an optimized schedule.
    The explicit obligations supplied by the reviewer are immutable. -/
namespace Sator.Laws
open Core

structure Body where
  arity : Nat
  code : List Inst
  output : Nat

def result (b : Body) (ρ : Env) : W :=
  execute (fun _ _ => 0) b.code b.arity ρ b.output

def Holds (D : Env → Prop) (b : Body) : Prop :=
  ∀ ρ, D ρ → result b ρ = 1

def Refines (D : Env → Prop) (source target : Body) : Prop :=
  ∀ ρ, D ρ → result source ρ = result target ρ

theorem transfer {D : Env → Prop} {b b' : Body}
    (hb : Holds D b) (he : Refines D b b') : Holds D b' := by
  intro ρ well
  rw [← he ρ well, hb ρ well]

theorem counterexample {D : Env → Prop} {b : Body} {ρ : Env}
    (valid : D ρ) (failure : result b ρ ≠ 1) : ¬ Holds D b :=
  fun proof => failure (proof ρ valid)

def Closed (reviewed : List Prop) : Prop :=
  reviewed ≠ [] ∧ ∀ claim ∈ reviewed, claim

inductive Evidence : List Prop → Prop where
  | nil : Evidence []
  | cons : P → Evidence rest → Evidence (P :: rest)

theorem complete {goals : List Prop} (nonempty : goals ≠ [])
    (proofs : Evidence goals) : Closed goals := by
  refine ⟨nonempty, ?_⟩
  clear nonempty
  induction proofs with
  | nil => simp
  | cons hp _ ih =>
    intro claim h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hp
    · exact ih claim hm

/-- A complete enumeration of an input domain is sufficient. A sample without
    the coverage proof cannot establish this implication. -/
theorem enumerate {D : Env → Prop} {b : Body} (xs : List Env)
    (covers : ∀ x, D x → x ∈ xs) (ok : ∀ x ∈ xs, result b x = 1) : Holds D b :=
  fun x hx => ok x (covers x hx)

theorem bool_domain (x : W) : Well .bit x ↔ ∃ b : Bool, bit b = x := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨b,rfl⟩
    exact bit_well b

/-- Registers outside the argument domain are irrelevant after a checked
    call-free expansion when the expansion agrees on their readings. -/
theorem all_inputs {D : Env → Prop} {b : Body} {A : Type} (encode : A → Env)
    (covers : ∀ ρ, D ρ → ∃ a, result b ρ = result b (encode a))
    (hp : ∀ a, result b (encode a) = 1) : Holds D b := by
  intro ρ h
  obtain ⟨a,he⟩ := covers ρ h
  exact he.trans (hp a)

#print axioms transfer
#print axioms complete
#print axioms enumerate
#print axioms bool_domain
#print axioms all_inputs
end Sator.Laws
