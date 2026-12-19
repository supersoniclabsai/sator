import Mir

/-!
A checked layout maps logical values to reusable physical words. The proof
uses the word net's demand order, including aliases in a single interaction.
Prior scratch contents are arbitrary. A worker can run multiple invocations
without clearing the frame. Never infer confidentiality from this equality.
-/
namespace Sator.Scratch
open Sator.Mir

abbrev Layout := Wire → Wire

def Holds (h : Layout) (xs : List Wire) (source frame : Values) : Prop :=
  ∀ i ∈ xs, frame (h i) = source i

/-- Unconsumed leaf count at one physical slot. -/
def reads (h : Layout) (xs : List Wire) (slot : Wire) : Nat :=
  (xs.map h).count slot

theorem debit (h : Layout) (i : Wire) (xs : List Wire) :
    reads h (i :: xs) (h i) = reads h xs (h i) + 1 := by simp [reads]

theorem other_count (h : Layout) (i slot : Wire) (xs : List Wire) (ne : slot ≠ h i) :
    reads h (i :: xs) slot = reads h xs slot := by simp [reads, List.count_cons_of_ne ne.symm]

theorem reuse_exclusive {h : Layout} {xs : List Wire} {slot : Wire}
    (free : reads h xs slot = 0) (i : Wire) (used : i ∈ xs) : h i ≠ slot := by
  intro alias
  have member : slot ∈ xs.map h := List.mem_map.mpr ⟨i, used, alias⟩
  exact Nat.ne_of_gt (List.count_pos_iff.mpr member) free

def available (h : Layout) : Net → Prop
  | .output _ => True
  | .step i _ k =>
    (i ∈ k.demand → reads h (k.demand.filter (· != i)) (h i) = 0) ∧ available h k

/-- Only demanded outputs are stored. All gate inputs are read from the
    old frame, even if an output reuses one of the input slots. -/
def schedule (h : Layout) : Net → Net
  | .output i => .output (h i)
  | .step i g k =>
    if i ∈ k.demand then .step (h i) (g.rename h) (schedule h k) else schedule h k

theorem schedule_correct (h : Layout) (k : Net) (ρ s : Values)
    (safe : available h k) (live : Holds h k.demand ρ s) :
    (schedule h k).eval s = k.eval ρ := by
  induction k generalizing ρ s with
  | output i => exact live i (by simp [Net.demand])
  | step i g k ih =>
    rw [available] at safe
    have keep : ∀ j ∈ k.demand, j ≠ i → s (h j) = ρ j := by
      intro j hj ne
      exact live j (by simp [Net.demand, hj, ne])
    rw [schedule, Net.eval]
    split
    · rename_i use
      rw [Net.eval, Gate.rename_eval g h ρ s (fun j hj => live j (by simp [Net.demand, hj]))]
      apply ih _ _ safe.2
      intro j hj
      by_cases eq : j = i
      · simp [put, eq]
      · have ne := reuse_exclusive (safe.1 use) j (by simp [hj,eq])
        simp [put, eq, ne, keep j hj eq]
    · rename_i dead
      apply ih _ _ safe.2
      intro j hj
      have ne : j ≠ i := by rintro rfl; contradiction
      simp [put, ne, keep j hj ne]

/-- Move all demanded arguments to their homes. Repeated loads of the same
    formal are harmless. Unused parameters need no write. -/
def load (h : Layout) (ρ : Values) : List Wire → Values → Values
  | [], s => s
  | i :: is, s => put (load h ρ is s) (h i) (ρ i)

def Distinct (h : Layout) (args : List Wire) : Prop :=
  ∀ i ∈ args, ∀ j ∈ args, h i = h j → i = j

theorem load_correct (h : Layout) (ρ s : Values) (args : List Wire)
    (disjoint : Distinct h args) : Holds h args ρ (load h ρ args s) := by
  induction args with
  | nil => simp [Holds]
  | cons i is ih =>
    intro j hj
    by_cases eq : h j = h i
    · have same := disjoint j hj i (by simp) eq
      simp [same, load, put]
    · have dne : j ≠ i := fun e => eq (congrArg h e)
      have tail : Distinct h is := by
        intro x hx y hy
        exact disjoint x (by simp [hx]) y (by simp [hy])
      simpa [load, put, eq] using ih tail j (by simpa [dne] using hj)

structure Plan where
  net : Net
  home : Layout
  params : List Wire
  safe : available home net
  disjoint : Distinct home params
  covered : ∀ i ∈ net.demand, i ∈ params

def invoke (p : Plan) (frame args : Values) : W :=
  (schedule p.home p.net).eval (load p.home args p.params frame)

/-- Agreement with the independent interaction reducer, for any reused frame. -/
theorem arbitrary_scratch (p : Plan) (frame args : Values) :
    p.net.run (supply args p.net.demand) = some (invoke p frame args, fun _ => []) := by
  rw [reduce_correct, invoke, schedule_correct p.home p.net args _ p.safe]
  intro i hi
  exact load_correct p.home args frame p.params p.disjoint i (p.covered i hi)

theorem invoke_eq (p : Plan) (frame args : Values) : invoke p frame args = p.net.eval args := by
  simpa [reduce_correct, eq_comm] using arbitrary_scratch p frame args

/-- Each row can have any prior frame, including the previous row's final frame. -/
def rows (p : Plan) (next : Values → Values → Values) (s : Values) : List Values → List W
  | [] => []
  | a :: as => invoke p s a :: rows p next (next s a) as

theorem row_order (p : Plan) (next : Values → Values → Values) (s : Values) (xs : List Values) :
    rows p next s xs = xs.map p.net.eval := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih => simp [rows, invoke_eq, ih]

theorem split_batch (p : Plan) (next : Values → Values → Values)
    (s t u : Values) (xs ys : List Values) :
    rows p next s (xs ++ ys) = rows p next t xs ++ rows p next u ys := by
  simp [row_order]

theorem row_bound {rows cols r c : Nat} (hr : r < rows) (hc : c < cols) :
    r * cols + c < rows * cols := by
  have h := Nat.mul_le_mul_right cols hr
  rw [Nat.succ_mul] at h
  omega

theorem separate_rows {r s cols i j : Nat} (lt : r < s) (hi : i < cols) :
    r*cols + i < s*cols + j := by
  have h := row_bound lt hi
  omega

/-- With a 16-word coherence line, a gap of 15 words keeps two frequently
    written frames on distinct lines for any word-aligned base address. -/
theorem disjoint_lines {base r s width i j : Nat} (lt : r < s) (hi : i < width) :
    (base + r * (width + 15) + i) / 16 < (base + s * (width + 15) + j) / 16 := by
  have h := Nat.mul_le_mul_right (width + 15) lt
  rw [Nat.succ_mul] at h
  omega

def footprint (frames width gap : Nat) : Nat :=
  frames * width + (frames - 1) * gap

theorem within_footprint {frames width gap r i : Nat} (hr : r < frames) (hi : i < width) :
    r * (width + gap) + i < footprint frames width gap := by
  have h := row_bound hr hi
  have g := Nat.mul_le_mul_right gap (show r ≤ frames - 1 by omega)
  rw [Nat.mul_add, footprint]
  omega

theorem budget {rows frames width gap limit : Nat} (fit : rows ≤ limit)
    (space : footprint frames width gap ≤ limit - rows) :
    rows + footprint frames width gap ≤ limit := by omega

#print axioms debit
#print axioms other_count
#print axioms schedule_correct
#print axioms arbitrary_scratch
#print axioms split_batch
#print axioms row_bound
#print axioms separate_rows
#print axioms disjoint_lines
#print axioms within_footprint
#print axioms budget
end Sator.Scratch
