import Build

/-! Root selection, explicit and implicit source selection and preservation of proof settings.
    A present path that fails to read has a different state from an absent one. -/
namespace Sator.Manifest
open Sator.Build

inductive Lookup (α : Type) where
  | missing
  | invalid
  | present (data : α)

def select (preferred : Lookup α) (fallback : Option α) : Option α :=
  match preferred with
  | .missing => fallback
  | .invalid => none
  | .present data => some data

def discover (explicit : Option α) (manifest : Lookup α) (single : Option α) :=
  explicit.or (select manifest single)

theorem explicit_wins (a : α) (m : Lookup α) (s : Option α) :
    discover (some a) m s = some a := rfl

theorem manifest_wins (a : α) (s : Option α) :
    discover none (.present a) s = some a := rfl

theorem no_fallback (s : Option α) : discover none .invalid s = none := rfl

theorem compatible (s : Option α) : discover none .missing s = s := rfl

structure Config where
  settings : Request
  source : Option Nat
  requires : List Nat
  version : Option (Nat × Nat × Nat)

def inputs (id : Nat) (m : Config) (preferred : Lookup Nat) (single : Option Nat) :
    Option (List Nat) := do
  let root ← discover m.source preferred single
  let _ ← choose [id] [id] root
  return root :: m.requires

theorem self_cycle (id : Nat) (m : Config) (p : Lookup Nat) (s : Option Nat)
    (h : discover m.source p s = some id) : inputs id m p s = none := by
  simp [inputs, h, choose]

theorem source_first (id : Nat) (m : Config) (p : Lookup Nat) (s : Option Nat)
    {files : List Nat} (h : inputs id m p s = some files) :
    ∃ root, discover m.source p s = some root ∧ root ≠ id ∧ files = root :: m.requires := by
  cases eq : discover m.source p s with
  | none => simp [inputs,eq] at h
  | some root =>
    by_cases hr : root = id
    · subst root
      rw [self_cycle id m p s eq] at h
      contradiction
    · simp [inputs,eq,choose,hr] at h
      exact ⟨root,rfl,hr,h.symm⟩

theorem no_weaken (m : Config) (cli : Request)
    (h : m.settings.verify) :
    (merge m.settings cli).verify ∧
      ∀ file ∈ m.settings.contracts, file ∈ (merge m.settings cli).contracts := by
  refine ⟨preserves_verification _ _ (.inl h),?_⟩
  intro file req
  exact (preserves_contracts _ _ _).mpr (.inl req)

#print axioms explicit_wins
#print axioms manifest_wins
#print axioms no_fallback
#print axioms compatible
#print axioms self_cycle
#print axioms source_first
#print axioms no_weaken
end Sator.Manifest
