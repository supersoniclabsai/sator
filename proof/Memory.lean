import Std

/-!
Slot-local ownership protocol. The capability identifies a slot in one arena.
All transitions are serialized at the slot. No claim about weak memory is needed
for this model. A write requires an exclusive loan. Release requires the owner.
-/
namespace Sator.Memory

inductive State where
  | vacant
  | owner
  | readers (extra : Nat) -- one plus the extra readers
  | writer
  | retired
  deriving DecidableEq

structure Slot where
  gen : Nat
  state : State
  deriving DecidableEq

def live (s : Slot) (key : Nat) : Prop :=
  s.gen = key ∧ s.state ≠ .vacant ∧ s.state ≠ .retired

def release (limit g : Nat) : Slot :=
  if g < limit then ⟨g+1, .vacant⟩ else ⟨g, .retired⟩

inductive Step (limit : Nat) : Slot → Slot → Prop where
  | allocate : Step limit ⟨g, .vacant⟩ ⟨g, .owner⟩
  | read : Step limit ⟨g, .owner⟩ ⟨g, .readers 0⟩
  | share : Step limit ⟨g, .readers n⟩ ⟨g, .readers (n+1)⟩
  | unshare : Step limit ⟨g, .readers (n+1)⟩ ⟨g, .readers n⟩
  | last : Step limit ⟨g, .readers 0⟩ ⟨g, .owner⟩
  | write : Step limit ⟨g, .owner⟩ ⟨g, .writer⟩
  | written : Step limit ⟨g, .writer⟩ ⟨g, .owner⟩
  | free : Step limit ⟨g, .owner⟩ (release limit g)

inductive Steps (limit : Nat) : Slot → Slot → Prop where
  | refl : Steps limit s s
  | snoc : Steps limit s t → Step limit t u → Steps limit s u

variable {n g key : Nat} {s t : Slot}

theorem generation_mono (h : Step n s t) : s.gen ≤ t.gen := by
  cases h <;> simp [release] <;> split <;> simp

theorem bounded (h : Steps n s t) (ok : s.gen ≤ n) : t.gen ≤ n := by
  induction h with
  | refl => exact ok
  | snoc _ h ih =>
    cases h <;> simp_all [release]
    split <;> simp <;> omega

theorem terminal (h : Steps n ⟨g, .retired⟩ t) : t = ⟨g, .retired⟩ := by
  induction h with
  | refl => rfl
  | snoc _ h ih => rw [ih] at h; cases h

theorem stale_forever (h : Steps n (release n g) t) : ¬live t g := by
  by_cases e : g < n
  · have h₀ : g < (release n g).gen := by simp [release, e]
    have mono : ∀ a b, Steps n a b → a.gen ≤ b.gen := by
      intro a b h
      induction h with
      | refl => exact Nat.le_refl _
      | snoc _ k ih => exact Nat.le_trans ih (generation_mono k)
    exact fun v => Nat.ne_of_lt (Nat.lt_of_lt_of_le h₀ (mono _ _ h)) v.1.symm
  · simp [release, e] at h
    simp [terminal h, live]

theorem no_release_under_loan (h : Step n s t)
    (loan : s.state = .writer ∨ ∃ r, s.state = .readers r) :
    t.gen = s.gen ∧ t.state ≠ .retired ∧ t.state ≠ .vacant := by
  cases h <;> simp_all

theorem access_exclusive (s : Slot) :
    ¬(s.state = .writer ∧ ∃ r, s.state = .readers r) := by
  rintro ⟨h, r, e⟩
  rw [h] at e
  contradiction

structure Handle where
  arena : Nat
  index : Nat
  generation : Nat

def Valid (arena : Nat) (cells : List Slot) (k : Handle) : Prop :=
  k.arena = arena ∧ ∃ c, cells[k.index]? = some c ∧ live c k.generation

theorem valid_bounds {a cs k} (h : Valid a cs k) : k.arena = a ∧ k.index < cs.length := by
  obtain ⟨ha, c, hi, _⟩ := h
  exact ⟨ha, (List.getElem?_eq_some_iff.mp hi).choose⟩

/-- A patch is the *complete* set of writes, including edits to boundary peers.
    Independence also requires reads to be stable under the other write set. -/
abbrev Heap := Nat → Slot
abbrev Patch := Nat → Option Slot
def applyPatch (p : Patch) (heap : Heap) : Heap := fun i => (p i).getD (heap i)

theorem disjoint_commute (x y : Patch) (d : ∀ i, x i = none ∨ y i = none) (heap : Heap) :
    applyPatch x (applyPatch y heap) = applyPatch y (applyPatch x heap) := by
  funext i
  rcases d i with h | h <;> simp [applyPatch, h]

theorem independent_schedule (x y : Heap → Patch) (heap : Heap)
    (hx : x (applyPatch (y heap) heap) = x heap)
    (hy : y (applyPatch (x heap) heap) = y heap)
    (d : ∀ i, x heap i = none ∨ y heap i = none) :
    applyPatch (x (applyPatch (y heap) heap)) (applyPatch (y heap) heap) =
    applyPatch (y (applyPatch (x heap) heap)) (applyPatch (x heap) heap) := by
  rw [hx, hy]
  exact disjoint_commute _ _ d heap

#print axioms stale_forever
#print axioms bounded
#print axioms no_release_under_loan
#print axioms valid_bounds
#print axioms independent_schedule
end Sator.Memory
