import Region

/-!
A pool with a bounded queue of pending records. A ticket is a generation-checked
handle. Once checked, the queue's private adjacency links use bare slot indices.
-/
namespace Sator.Region
open Sator.Memory

variable {α : Type} {a b : Region α} {k : Handle} {v : α}

def occupied : Cell α → Bool
  | .value .. => true
  | _ => false

def reusable : Cell α → Bool
  | .empty _ => true
  | _ => false

def retired : Cell α → Bool
  | .retired _ => true
  | _ => false

def count (a : Region α) (f : Cell α → Bool) (xs : List Nat) : Nat :=
  (xs.filter fun i => f (a.cells i)).length

def total (a : Region α) (f : Cell α → Bool) : Nat := count a f (List.range a.capacity)

theorem census (a : Region α) (xs : List Nat) :
    count a occupied xs + count a reusable xs + count a retired xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    unfold count at *
    simp [occupied, reusable, retired] at ih
    cases h : a.cells i <;> simp [h, occupied, reusable, retired] <;> omega

theorem tally {xs : List Nat} (f : Cell α → Bool) (nd : xs.Nodup)
    (m : ∀ i, i ∈ xs ↔ i < a.capacity ∧ f (a.cells i)) : xs.length = total a f := by
  unfold total count
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup nd (List.Nodup.sublist List.filter_sublist List.nodup_range)).mpr
  intro i
  simp [m]

theorem accounting (good : Good a) :
    total a occupied + a.free.length + total a retired = a.capacity := by
  have f : a.free.length = total a reusable := by
    apply tally reusable good.1
    intro i
    rw [good.2.1 i]
    cases a.cells i <;> simp [reusable]
  rw [f]
  exact (census a _).trans List.length_range

def Pending (a : Region α) (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ i, i ∈ xs ↔ i < a.capacity ∧ occupied (a.cells i)

theorem pending_empty (α : Type) (id cap n : Nat) : Pending (initial α id cap n) [] := by
  simp [Pending, initial, occupied]

theorem bounded_queue {xs : List Nat} (good : Good a) (pending : Pending a xs) :
    xs.length + a.free.length + total a retired = a.capacity := by
  rw [tally occupied pending.1 pending.2, accounting good]

theorem full {xs : List Nat} (good : Good a) (pending : Pending a xs) (job : α) :
    insert a job = none ↔ xs.length + total a retired = a.capacity := by
  have h := bounded_queue good pending
  cases e : a.free <;> simp [insert, e] at h ⊢ <;> omega

theorem queued {xs : List Nat} (good : Good a) (pending : Pending a xs)
    (ok : insert a v = some (k, b)) : Pending b (xs ++ [k.index]) := by
  obtain ⟨_, own, adv, _, others⟩ := insert_spec good ok
  have fresh : k.index ∉ xs := by
    intro h
    have occ := ((pending.2 _).mp h).2
    have mem : k.index ∈ a.free := by
      cases e : a.free with
      | nil => simp [insert, e] at ok
      | cons i is =>
        simp [insert, e] at ok
        rw [← ok.1]
        simp
    obtain ⟨_, g, eq⟩ := (good.2.1 _).mp mem
    simp [eq, occupied] at occ
  constructor
  · rw [List.nodup_append]
    refine ⟨pending.1, by simp, ?_⟩
    intro i hi j hj e
    simp at hj
    exact fresh ((e.trans hj) ▸ hi)
  · intro i
    by_cases h : i = k.index
    · simp [h, own.2.1, own.2.2, occupied]
    · simp [pending.2, others i h, adv.2.1, h]

theorem dispatched_or_cancelled {before after : List Nat}
    (pending : Pending a (before ++ k.index :: after)) :
    Pending (remove a k) (before ++ after) := by
  constructor
  · apply List.Nodup.sublist _ pending.1
    exact List.Sublist.append_left (List.Sublist.cons _ (List.Sublist.refl _)) before
  · intro i
    by_cases h : i = k.index
    · have nd := pending.1
      simp [List.nodup_append, List.nodup_cons] at nd
      have missing : k.index ∉ before := fun mem => nd.2.2 _ mem |>.1 rfl
      by_cases e : k.generation < a.limit <;>
        simp [h, remove, update, recycle, e, occupied, missing, nd.2.1.1]
    · simpa [remove, update, h] using pending.2 i

/-- The left and right sentinels are None. An edge records both
    the successor of its left endpoint and the predecessor of its right. -/
abbrev Endpt := Option Nat
abbrev Edge := Endpt × Endpt

def path (left : Endpt) : List Nat → Endpt → List Edge
  | [], right => [(left, right)]
  | i :: xs, right => (left, some i) :: path (some i) xs right

def first : List Nat → Endpt → Endpt
  | [], right => right
  | i :: _, _ => some i

def last (left : Endpt) : List Nat → Endpt
  | [] => left
  | i :: xs => last (some i) xs

def front (left : Endpt) : List Nat → List Edge
  | [] => []
  | i :: xs => (left, some i) :: front (some i) xs

def back : List Nat → Endpt → List Edge
  | [], _ => []
  | i :: xs, right => path (some i) xs right

theorem neighbors (l r : Endpt) (xs ys : List Nat) :
    path l (xs ++ ys) r = front l xs ++ [(last l xs, first ys r)] ++ back ys r := by
  induction xs generalizing l with
  | nil => cases ys <;> rfl
  | cons i is ih => simp [path, front, last, ih]

/-- Insertion at the tail and removal at the head or anywhere in the
    middle are inverse local edits. No other predecessor or successor changes. -/
theorem splice (l r : Endpt) (xs ys : List Nat) (i : Nat) :
    path l (xs ++ i :: ys) r =
      front l xs ++ [(last l xs, some i), (some i, first ys r)] ++ back ys r ∧
    path l (xs ++ ys) r = front l xs ++ [(last l xs, first ys r)] ++ back ys r := by
  refine ⟨?_, neighbors _ _ _ _⟩
  rw [neighbors l r xs (i :: ys)]
  cases ys <;> simp [first, back, path, List.append_assoc]

#print axioms accounting
#print axioms bounded_queue
#print axioms full
#print axioms queued
#print axioms dispatched_or_cancelled
#print axioms splice
end Sator.Region
