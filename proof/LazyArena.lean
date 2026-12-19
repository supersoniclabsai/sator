import Worklist

/-! A prefix of initialized cells and a stack of recycled indices.
    The untouched suffix is represented by its endpoints. Logical cells in
    that suffix are mathematical defaults, never reads of reserved bytes. -/
namespace Sator.LazyArena
open Region
open Memory

variable {α : Type}

structure Storage (α : Type) where
  id : Nat
  cap : Nat
  limit : Nat
  high : Nat
  stack : List Nat
  cell : Nat → Cell α

def order (s : Storage α) := s.stack ++ List.range' s.high (s.cap - s.high)

def eager (s : Storage α) : Region.Region α :=
  ⟨s.id, s.cap, s.limit, order s, s.cell⟩

structure Valid (s : Storage α) : Prop where
  fits : s.high ≤ s.cap
  used : ∀ i ∈ s.stack, i < s.high
  virgin : ∀ i, s.high ≤ i → s.cell i = .empty 0
  good : Good (eager s)

def empty (α : Type) (id cap limit : Nat) : Storage α :=
  ⟨id, cap, limit, 0, [], fun _ => .empty 0⟩

theorem initial_equiv (α : Type) (id cap limit : Nat) :
    eager (empty α id cap limit) = initial α id cap limit := by
  simp [eager, order, empty, initial, List.range_eq_range']

theorem initial_valid (α : Type) (id cap limit : Nat) : Valid (empty α id cap limit) := by
  refine ⟨Nat.zero_le _, by simp [empty], fun _ _ => rfl, ?_⟩
  rw [initial_equiv]
  exact initial_good ..

variable {s t : Storage α} {k j : Handle} {v w : α}

def remaining (s : Storage α) := s.stack.length + (s.cap - s.high)

theorem remaining_equiv (s : Storage α) : (eager s).free.length = remaining s := by
  simp [eager, order, remaining]

theorem counts (ok : Valid s) :
    let a := eager s
    total a occupied + remaining s + total a retired = s.cap ∧
    total a occupied = s.high - s.stack.length - total a retired ∧
    s.stack.length + total a retired ≤ s.high := by
  have h := accounting ok.good
  rw [remaining_equiv] at h
  change total (eager s) occupied + remaining s + total (eager s) retired = s.cap at h
  have := ok.fits
  dsimp only
  unfold remaining at *
  omega

theorem owned_prefix (ok : Valid s) (own : Own (eager s) k v) : k.index < s.high := by
  apply Nat.lt_of_not_ge
  intro h
  have virgin := ok.virgin _ h
  change (eager s).cells k.index = .empty 0 at virgin
  rw [own.2.2] at virgin
  contradiction

theorem checked_lookup (ok : Valid s) (k : Handle) :
    (if k.index < s.high then lookup (eager s) k else none) = lookup (eager s) k := by
  split
  · rfl
  · rename_i absent
    cases e : lookup (eager s) k with
    | none => rfl
    | some x => exact (absent (owned_prefix ok (lookup_iff.mp e))).elim

/-- Reuse the newest release first. Only an empty stack permits a new
    generation-zero occupant at the end of the initialized prefix. -/
def put (s : Storage α) (v : α) : Option (Handle × Storage α) :=
  match s.stack with
  | i :: rest =>
    let g := (s.cell i).project.gen
    some (⟨s.id, i, g⟩, {s with stack := rest, cell := update s.cell i (.value g v)})
  | [] =>
    if s.high < s.cap then
      some (⟨s.id, s.high, 0⟩,
        {s with high := s.high + 1, cell := update s.cell s.high (.value 0 v)})
    else none

theorem reuse_first (s : Storage α) (v : α) {i : Nat} {rest : List Nat}
    (top : s.stack = i :: rest) :
    (put s v).map Prod.fst = some ⟨s.id, i, (s.cell i).project.gen⟩ := by
  simp [put, top]

theorem fresh_first (s : Storage α) (v : α)
    (unused : s.stack = []) (room : s.high < s.cap) :
    (put s v).map Prod.fst = some ⟨s.id, s.high, 0⟩ := by
  simp [put, unused, room]

theorem exhausted (s : Storage α) (v : α) :
    put s v = none ↔ remaining s = 0 := by
  cases h : s.stack <;> simp [put, h, remaining] <;> omega

def expose (r : Handle × Storage α) := (r.1, eager r.2)

theorem put_equiv (ok : Valid s) (v : α) :
    (put s v).map expose = Region.insert (eager s) v := by
  cases h : s.stack with
  | cons i rest => simp [put, h, expose, eager, Region.insert, order, install]
  | nil =>
    by_cases room : s.high < s.cap
    · have succ : s.cap - s.high = s.cap - (s.high + 1) + 1 := by omega
      simp [put, h, room, expose, eager, Region.insert, order, install, succ,
        List.range'_succ, ok.virgin s.high (Nat.le_refl _), Cell.project]
    · have zero : s.cap - s.high = 0 := by omega
      simp [put, h, room, eager, Region.insert, order, zero]

theorem put_valid (ok : Valid s) (step : put s v = some (k,t)) :
    Valid t ∧ Own (eager t) k v ∧ Advances (eager s) (eager t) ∧
    remaining t + 1 = remaining s := by
  have mapped := put_equiv ok v
  rw [step] at mapped
  have spec := insert_spec ok.good mapped.symm
  refine ⟨⟨?_, ?_, ?_, spec.1⟩, spec.2.1, spec.2.2.1, ?_⟩
  · unfold put at step
    split at step
    · cases step
      exact ok.fits
    · split at step
      · cases step
        exact ‹s.high < s.cap›
      · contradiction
  · intro i hi
    unfold put at step
    split at step
    · rename_i j rest top
      cases step
      exact ok.used i (by rw [top]; exact List.mem_cons_of_mem _ hi)
    · split at step
      · cases step
        exact Nat.lt_trans (ok.used _ hi) (Nat.lt_succ_self _)
      · contradiction
  · intro i fresh
    unfold put at step
    split at step
    · rename_i j rest top
      cases step
      have lt := ok.used j (by simp [top])
      change s.high ≤ i at fresh
      simp [update, show i ≠ j by omega, ok.virgin _ fresh]
    · split at step
      · cases step
        change s.high + 1 ≤ i at fresh
        simp [update, show i ≠ s.high by omega, ok.virgin i (by omega)]
      · contradiction
  · rw [← remaining_equiv, ← remaining_equiv]
    exact spec.2.2.2.1

def take (s : Storage α) (k : Handle) : Storage α :=
  {s with
    stack := if k.generation < s.limit then k.index :: s.stack else s.stack
    cell := update s.cell k.index (recycle s.limit k.generation)}

theorem take_equiv (s : Storage α) (k : Handle) :
    eager (take s k) = Region.remove (eager s) k := by
  unfold eager take Region.remove order
  dsimp only
  split <;> rfl

theorem take_valid (ok : Valid s) (own : Own (eager s) k v) : Valid (take s k) := by
  have live := owned_prefix ok own
  refine ⟨ok.fits, ?_, ?_, ?_⟩
  · intro i hi
    change i < s.high
    unfold take at hi
    dsimp only at hi
    split at hi
    · rcases List.mem_cons.mp hi with rfl | mem
      · exact live
      · exact ok.used _ mem
    · exact ok.used _ hi
  · intro i fresh
    change s.high ≤ i at fresh
    simp [take, update, show i ≠ k.index by omega, ok.virgin i fresh]
  · rw [take_equiv]
    exact (remove_spec ok.good own).1

theorem release_order (s : Storage α) (k : Handle) :
    order (take s k) =
      if k.generation < s.limit then k.index :: order s else order s := by
  unfold take order
  dsimp only
  split <;> rfl

theorem retired_permanently (last : k.generation = s.limit)
    (later : Future (eager (take s k)) (eager t))
    (valid : Valid t) :
    order (take s k) = order s ∧ k.index ∉ order t ∧ lookup (eager t) k = none := by
  rw [take_equiv] at later
  refine ⟨by simp [release_order, last], ?_, stale_lookup later⟩
  intro appears
  have steps := (project_future later k.index).2
  simp [Region.remove, update, recycle, eager, last, Cell.project] at steps
  have terminal := Memory.terminal steps
  obtain ⟨_, g, eg⟩ := (valid.good.2.1 k.index).mp appears
  change t.cell k.index = .empty g at eg
  simp [eg] at terminal

theorem contract_guard (s : Storage α) (k j : Handle) :
    (0 < remaining s ∨ k.generation < s.limit ∨ j.generation < s.limit) ↔
    canContract (eager s) k j := by
  unfold canContract
  rw [← List.length_pos_iff, remaining_equiv]
  rfl

theorem contract_equiv (ok : Valid s) (left : Own (eager s) k v)
    (right : Own (eager s) j w) (ne : j.index ≠ k.index) (out : α) :
    (put (take (take s k) j) out).map expose =
      Region.insert (Region.remove (Region.remove (eager s) k) j) out := by
  have right' : Own (eager (take s k)) j w := by
    rw [take_equiv]
    exact other_unchanged right ne
  rw [put_equiv (take_valid (take_valid ok left) right'), take_equiv, take_equiv]

theorem both_terminal (s : Storage α) (k j : Handle) (out : α)
    (left : k.generation = s.limit) (right : j.generation = s.limit)
    (noReleased : s.stack = []) :
    (put (take (take s k) j) out).map Prod.fst =
      if s.high < s.cap then some ⟨s.id, s.high, 0⟩ else none := by
  simp only [take, left, right, Nat.lt_irrefl, ↓reduceIte, noReleased]
  unfold put
  simp only
  split <;> rfl

theorem sentinel (ok : Valid s) (bound : s.cap ≤ 2^32-1) (live : Own (eager s) k v) :
    k.index < 2^32-1 ∧ total (eager s) retired + 1 ≤ 2^32-1 := by
  have h := (counts ok).1
  have owner : 0 < total (eager s) occupied := by
    unfold total count
    apply List.length_pos_iff.mpr
    exact List.ne_nil_of_mem (a := k.index) (by simp [live.2.1, live.2.2, occupied])
  have hi := ok.fits
  have kidx := owned_prefix ok live
  omega

#print axioms initial_equiv
#print axioms initial_valid
#print axioms remaining_equiv
#print axioms counts
#print axioms owned_prefix
#print axioms checked_lookup
#print axioms reuse_first
#print axioms fresh_first
#print axioms exhausted
#print axioms put_equiv
#print axioms put_valid
#print axioms take_equiv
#print axioms take_valid
#print axioms release_order
#print axioms retired_permanently
#print axioms contract_guard
#print axioms contract_equiv
#print axioms both_terminal
#print axioms sentinel

end Sator.LazyArena
