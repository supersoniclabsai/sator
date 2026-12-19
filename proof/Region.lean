import Memory

/-!
Fixed-size slots and a LIFO stack of reusable indices. The list has its top at the
front. The concrete storage may use the end of a vector instead. Step relations
cover successful exclusive owner transitions. Memory.lean provides borrow and
retirement semantics. Payloads can carry arbitrary, non-owning graph edges.
-/

namespace Sator.Region
open Sator.Memory

inductive Cell (α : Type) where
  | empty (g : Nat)
  | value (g : Nat) (v : α)
  | retired (g : Nat)

variable {α : Type}

def Cell.project : Cell α → Slot
  | .empty g => ⟨g, .vacant⟩
  | .value g _ => ⟨g, .owner⟩
  | .retired g => ⟨g, .retired⟩

structure Region (α : Type) where
  name : Nat
  capacity : Nat
  limit : Nat
  free : List Nat
  cells : Nat → Cell α

def Good (a : Region α) : Prop :=
  a.free.Nodup ∧
  (∀ i, i ∈ a.free ↔ i < a.capacity ∧ ∃ g, a.cells i = .empty g) ∧
  (∀ i, (a.cells i).project.gen ≤ a.limit)

def initial (α : Type) (name capacity limit : Nat) : Region α :=
  ⟨name, capacity, limit, List.range capacity, fun _ => .empty 0⟩

theorem initial_good (α : Type) (name capacity limit : Nat) :
    Good (initial α name capacity limit) := by
  simp [Good, initial, Cell.project, List.nodup_range]

/-- A successful identity allocation emits the old number and strictly advances
    the counter. After the final representable successor the counter stays put. -/
def fresh (bound c : Nat) : Option (Nat × Nat) :=
  if c < bound then some (c, c+1) else none

theorem fresh_later {b c id c' d id' d' : Nat}
    (h : fresh b c = some (id, c')) (later : c' ≤ d)
    (h' : fresh b d = some (id', d')) : id ≠ id' ∧ c' ≤ b ∧ d' ≤ b := by
  simp [fresh] at h h'
  omega

def Own (a : Region α) (k : Handle) (v : α) : Prop :=
  k.arena = a.name ∧ k.index < a.capacity ∧ a.cells k.index = .value k.generation v

def lookup (a : Region α) (k : Handle) : Option α := do
  if k.arena ≠ a.name ∨ k.index ≥ a.capacity then none else
  match a.cells k.index with
  | .value g x => if g = k.generation then some x else none
  | _ => none

variable {a : Region α} {k j : Handle} {v w : α}

theorem lookup_iff : lookup a k = some v ↔ Own a k v := by
  unfold lookup Own
  cases a.cells k.index <;> simp <;> grind

theorem key_bound (h : Own a k v) : k.arena = a.name ∧ k.index < a.capacity :=
  ⟨h.1, h.2.1⟩

theorem vacant_excludes (good : Good a) (h : Own a k v) : k.index ∉ a.free := by
  intro mem
  obtain ⟨_, g, eq⟩ := (good.2.1 k.index).mp mem
  rw [h.2.2] at eq
  contradiction

def update (f : Nat → Cell α) (i : Nat) (v : Cell α) : Nat → Cell α :=
  fun j => if j = i then v else f j

def install (a : Region α) (i g : Nat) (rest : List Nat) (v : α) : Region α :=
  {a with free := rest, cells := update a.cells i (.value g v)}

def insert (a : Region α) (v : α) : Option (Handle × Region α) :=
  match a.free with
  | [] => none
  | i :: rest =>
    let g := (a.cells i).project.gen
    some (⟨a.name, i, g⟩, install a i g rest v)

/-- All other cells keep their state. A payload can only move into a vacancy
    and out through the owner's release rule. -/
def Advances (a b : Region α) : Prop :=
  a.name = b.name ∧ a.capacity = b.capacity ∧ a.limit = b.limit ∧
  ∀ i, (a.cells i).project = (b.cells i).project ∨
       Step a.limit (a.cells i).project (b.cells i).project

theorem insert_spec {b : Region α} (good : Good a) (ok : insert a v = some (k, b)) :
    Good b ∧ Own b k v ∧ Advances a b ∧ b.free.length + 1 = a.free.length ∧
    ∀ i, i ≠ k.index → b.cells i = a.cells i := by
  rcases good with ⟨nodup, free, bounds⟩
  cases e : a.free with
  | nil => simp [insert, e] at ok
  | cons i is =>
    obtain ⟨lt, gen, cell⟩ := (free i).mp (by simp [e])
    simp [insert, e, cell, Cell.project] at ok
    obtain ⟨rfl, rfl⟩ := ok
    rw [e, List.nodup_cons] at nodup
    refine ⟨⟨nodup.2, ?_, ?_⟩, ?_, ⟨rfl,rfl,rfl,?_⟩, ?_, ?_⟩
    · intro j
      by_cases h : j = i
      · simp [install, update, h, nodup.1]
      · simpa [e, install, update, h] using free j
    · intro j
      by_cases h : j = i
      · simpa [install, update, h, cell, Cell.project] using bounds i
      · simpa [install, update, h] using bounds j
    · simp [Own, install, update, lt]
    · intro j
      by_cases h : j = i
      · subst j
        right
        rw [cell]
        simp only [install, update, ↓reduceIte, Cell.project]
        exact .allocate
      · left
        simp [install, update, h]
    · simp [install]
    · intro j h
      simp [install, update, show j ≠ i from h]

def recycle (limit g : Nat) : Cell α :=
  if g < limit then .empty (g+1) else .retired g

theorem recycle_project (limit g : Nat) :
    (recycle (α := α) limit g).project = release limit g := by
  unfold recycle release
  split <;> rfl

def remove (a : Region α) (k : Handle) : Region α :=
  {a with
    free := if k.generation < a.limit then k.index :: a.free else a.free
    cells := update a.cells k.index (recycle a.limit k.generation)}

theorem remove_spec (good : Good a) (ok : Own a k v) :
    Good (remove a k) ∧ Advances a (remove a k) ∧
    (remove a k).free.length = a.free.length + (if k.generation < a.limit then 1 else 0) ∧
    (remove a k).cells k.index = recycle a.limit k.generation := by
  have unused := vacant_excludes good ok
  rcases good with ⟨nd, free, bound⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨rfl,rfl,rfl,?_⟩, ?_, ?_⟩
  · simp only [remove]
    split <;> simp [nd, unused]
  · intro i
    by_cases ei : i = k.index
    · subst i
      by_cases h : k.generation < a.limit <;>
        simp [remove, update, recycle, h, ok.2.1, unused]
    · by_cases h : k.generation < a.limit <;>
        simpa [remove, update, h, ei] using free i
  · intro i
    by_cases ei : i = k.index
    · subst i
      have b := bound k.index
      simp [ok.2.2, Cell.project] at b
      simp [remove, update, recycle_project, release]
      split <;> simp <;> omega
    · simpa [remove, update, ei] using bound i
  · intro i
    by_cases ei : i = k.index
    · subst i
      right
      simp only [remove, update, ↓reduceIte, ok.2.2, recycle_project]
      exact .free
    · left
      simp [remove, update, ei]
  · by_cases h : k.generation < a.limit <;> simp [remove, h]
  · simp [remove, update]

theorem other_unchanged (h : Own a j w) (ne : j.index ≠ k.index) :
    Own (remove a k) j w := by
  simpa [Own, remove, update, ne] using h

inductive Future : Region α → Region α → Prop where
  | refl : Future s s
  | snoc : Future s t → Advances t u → Future s u

theorem project_future {b : Region α} (h : Future a b) (i : Nat) :
    a.limit = b.limit ∧ Steps a.limit (a.cells i).project (b.cells i).project := by
  induction h with
  | refl => exact ⟨rfl, .refl⟩
  | snoc _ adv ih =>
    refine ⟨ih.1.trans adv.2.2.1, ?_⟩
    rcases adv.2.2.2 i with eq | step
    · rw [← eq]
      exact ih.2
    · rw [← ih.1] at step
      exact .snoc ih.2 step

theorem stale_lookup {b : Region α} (h : Future (remove a k) b) :
    lookup b k = none := by
  have p := (project_future h k.index).2
  simp only [remove, update, ↓reduceIte, recycle_project] at p
  have stale := stale_forever p
  cases l : lookup b k with
  | none => rfl
  | some x =>
    have own := lookup_iff.mp l
    exfalso
    apply stale
    simp [live, own.2.2, Cell.project]

/-- A full arena can still contract two inputs if at least one slot
    may be immediately reused. The error path needs no rollback. -/
def canContract (a : Region α) (k j : Handle) : Prop :=
  a.free ≠ [] ∨ k.generation < a.limit ∨ j.generation < a.limit

theorem pair_spec (good : Good a) (left : Own a k v) (right : Own a j w)
    (ne : j.index ≠ k.index) (out : α) :
    canContract a k j ↔ ∃ p b, insert (remove (remove a k) j) out = some (p, b) ∧
      Good b ∧ Own b p out ∧ lookup b k = none ∧ lookup b j = none := by
  have r := remove_spec good left
  have r' := remove_spec r.1 (other_unchanged right ne)
  let c := remove (remove a k) j
  have avail : canContract a k j ↔ c.free ≠ [] := by
    have e : c.free.length = a.free.length +
        (if k.generation < a.limit then 1 else 0) +
        (if j.generation < a.limit then 1 else 0) := by unfold c; rw [r'.2.2.1, r.2.2.1]; rfl
    unfold canContract
    rw [← List.length_pos_iff, ← List.length_pos_iff, e]
    split <;> split <;> omega
  rw [avail]
  constructor
  · intro h
    obtain ⟨p, b, e⟩ : ∃ p b, insert c out = some (p, b) := by
      cases he : c.free with
      | nil => contradiction
      | cons i is => simp [insert, he]
    have spec := insert_spec r'.1 e
    exact ⟨p, b, e, spec.1, spec.2.1,
           stale_lookup (.snoc (.snoc .refl r'.2.1) spec.2.2.1),
           stale_lookup (.snoc .refl spec.2.2.1)⟩
  · rintro ⟨p,b,e,_⟩ nil
    change insert c out = some (p,b) at e
    simp [insert, nil] at e

#print axioms initial_good
#print axioms fresh_later
#print axioms lookup_iff
#print axioms insert_spec
#print axioms remove_spec
#print axioms stale_lookup
#print axioms pair_spec
end Sator.Region
