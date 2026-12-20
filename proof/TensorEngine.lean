import Std

/-! A bank of ten programmable binary dot products. The element width,
pipeline delay and host decision rule are part of the specification.
The lowering of the scalar cells is checked separately by TENET. -/
namespace Sator.TensorEngine

abbrev Bits := Nat → Bool
def agree (x w : Bits) : Bits := fun i => x i == w i

def count (f : Bits) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => count f lo n + if f (lo + n) then 1 else 0

def bipolar (f : Bits) (lo : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => bipolar f lo n + if f (lo + n) then 1 else -1

theorem bipolar_score (f : Bits) (lo n : Nat) :
    2 * (count f lo n : Int) - n = bipolar f lo n := by
  induction n with
  | zero => simp [count, bipolar]
  | succ n ih =>
    cases h : f (lo + n) <;> simp [count, bipolar, h] <;> omega

theorem score_order (s t n : Nat) :
    (2 * (s : Int) - n ≤ 2 * (t : Int) - n) ↔ s ≤ t := by omega

theorem count_le (f : Bits) (lo n : Nat) : count f lo n ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => simp only [count]; split <;> omega

theorem partition (f : Bits) (lo m n : Nat) :
    count f lo (m + n) = count f lo m + count f (lo + m) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Nat.add_succ, count, ih]
    simp only [count]
    simp only [Nat.add_assoc]

def span (level : Nat) := 4 * 2 ^ level
def width (level : Nat) := 3 + level

theorem fits (f : Bits) (lo k : Nat) :
    count f lo (span k) < 2 ^ width k := by
  have h := count_le f lo (span k)
  have hp := Nat.pow_pos (by decide : 0 < 2) (n := k)
  unfold span at h ⊢
  rw [width, Nat.pow_add]
  omega

theorem tight (k : Nat) :
    count (fun _ => true) 0 (span k) = 2 ^ (width k - 1) := by
  have full (n : Nat) : count (fun _ => true) 0 n = n := by
    induction n <;> simp_all [count]
  rw [full, show width k - 1 = 2 + k by unfold width; omega, Nat.pow_add]
  rfl

def reg (mask level : Nat) : Nat :=
  if level = 4 ∨ mask.testBit level then 1 else 0

def delay (mask : Nat) : Nat → Nat
  | 0 => reg mask 0
  | k + 1 => delay mask k + reg mask (k + 1)

def latency (mask : Nat) := delay mask 4

theorem latency_range (mask : Nat) : 1 ≤ latency mask ∧ latency mask ≤ 5 := by
  have h (l : Nat) : reg mask l ≤ 1 := by unfold reg; split <;> omega
  have last : reg mask 4 = 1 := by simp [reg]
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  simp [latency, delay, last]
  omega

-- Each cut reads the corresponding wire one cycle earlier. The selected
-- data is meaningful only when the aligned validity token is present.
def tree (mask : Nat) (f : Nat → Bits) : Nat → Nat → Nat → Nat
  | 0, j, t => count (f (t - reg mask 0)) (j * 4) 4 % 8
  | k + 1, j, t =>
    let source := t - reg mask (k + 1)
    (tree mask f k (2 * j) source + tree mask f k (2 * j + 1) source)
      % 2 ^ width (k + 1)

theorem tree_exact (mask : Nat) (f : Nat → Bits) (t k j : Nat) :
    tree mask f k j (t + delay mask k) = count (f t) (j * span k) (span k) := by
  induction k generalizing j with
  | zero =>
    simp only [tree, delay, Nat.add_sub_cancel]
    exact Nat.mod_eq_of_lt (fits (f t) (j * 4) 0)
  | succ k ih =>
    have step : span (k + 1) = span k + span k := by
      simp only [span, Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    have pos : (2 * j) * span k = j * span (k + 1) := by
      rw [step, Nat.mul_add, Nat.two_mul, Nat.add_mul]
    rw [tree, delay, ← Nat.add_assoc, Nat.add_sub_cancel]
    simp only [ih, Nat.add_mul, Nat.one_mul, pos]
    rw [← partition, ← step]
    exact Nat.mod_eq_of_lt (fits (f t) _ _)

structure Bank where
  loaded : Nat → Bool
  weights : Nat → Bits

structure Request where
  reset : Bool
  write : Bool
  row : Nat
  valid : Bool
  data : Bits

def ready (b : Bank) := (List.range 10).all b.loaded
def accepted (b : Bank) (q : Request) :=
  !q.reset && !q.write && q.valid && ready b

def advance (b : Bank) (q : Request) : Bank :=
  if q.reset then { b with loaded := fun _ => false }
  else if q.write && q.row < 10 then
    ⟨fun i => i == q.row || b.loaded i,
     fun i => if i = q.row then q.data else b.weights i⟩
  else b

theorem accepted_snapshot {b : Bank} {q : Request} (h : accepted b q = true) :
    advance b q = b ∧ ∀ i < 10, b.loaded i = true := by
  simp [accepted, ready, List.all_eq_true] at h
  exact ⟨by simp [advance, h.1.1.1, h.1.1.2], h.2⟩

theorem invalidate (b : Bank) (q : Request) (r : q.reset = true) :
    ready (advance b q) = false ∧ accepted b q = false := by
  simp [advance, r, accepted, ready, List.all_eq_false]
  exact ⟨0, by decide⟩

theorem overwrite (b : Bank) (q : Request) (r : q.reset = false)
    (w : q.write = true) (h : q.row < 10) :
    accepted b q = false ∧ (advance b q).weights q.row = q.data ∧
    (advance b q).loaded q.row = true ∧
    ∀ i ≠ q.row, (advance b q).weights i = b.weights i ∧
        (advance b q).loaded i = b.loaded i := by
  simp [accepted, advance, r, w, h]
  intro i ne
  simp [ne]

theorem invalid_row (b : Bank) (q : Request) (r : q.reset = false)
    (w : q.write = true) (h : 10 ≤ q.row) :
    accepted b q = false ∧ advance b q = b := by
  simp [accepted, advance, r, w, Nat.not_lt.mpr h]

def validAt (start reset : Nat → Bool) : Nat → Nat → Bool
  | 0, t => start t
  | _ + 1, 0 => false
  | d + 1, t + 1 => !reset (t + 1) && validAt start reset d t

theorem warmup (start reset : Nat → Bool) (t d : Nat) (h : t < d) :
    validAt start reset d t = false := by
  induction d generalizing t with
  | zero => omega
  | succ d ih =>
    cases t with
    | zero => rfl
    | succ t => simp [validAt, ih t (by omega)]

theorem valid_exact (start reset : Nat → Bool) (t d : Nat) :
    validAt start reset d (t + d) = true ↔
      start t = true ∧ ∀ i < d, reset (t + i + 1) = false := by
  induction d with
  | zero => simp [validAt]
  | succ d ih =>
    rw [Nat.add_succ t d, validAt, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro ⟨last, first, rest⟩
      refine ⟨first, fun i h => ?_⟩
      by_cases e : i = d
      · exact e.symm ▸ last
      · exact rest i (by omega)
    · exact fun ⟨first, all⟩ => ⟨all d (by omega), first, fun i h => all i (by omega)⟩

-- The bank may change at any subsequent edge, even during reduction.
theorem stream_score (mask : Nat) (b : Nat → Bank) (q : Nat → Request) (t row : Nat)
    (v : validAt (fun u => accepted (b u) (q u)) (fun u => (q u).reset)
      (latency mask) (t + latency mask) = true) :
    2 * (tree mask (fun u => agree (q u).data ((advance (b u) (q u)).weights row))
        4 0 (t + latency mask) : Int) - 64 =
      bipolar (agree (q t).data ((b t).weights row)) 0 64 := by
  have launch := ((valid_exact _ _ _ _).mp v).1
  rw [latency, tree_exact, (accepted_snapshot launch).1, Nat.zero_mul]
  exact bipolar_score _ _ 64

-- The replay tool builds the independent instruction list and its exact
-- 32-bit encoding. Slots 0 through 15 count four pairs each. Later slots
-- consume the previous level in adjacent pairs within the same row.
structure Cell where
  row : Nat
  level : Nat
  slot : Nat
  a : Nat
  b : Nat
  bits : Nat
  cut : Nat
  deriving DecidableEq, Repr

def lanes (k : Nat) := 16 / 2 ^ k
def base (k : Nat) := 32 - 2 * lanes k

def cell (mask r k j : Nat) : Cell :=
  let first := if k = 0 then j * 4 else base (k - 1) + 2 * j
  ⟨r, k, base k + j, first, if k = 0 then first else first + 1,
    width k, reg mask k⟩

def Cell.encode (c : Cell) : Nat :=
  c.row + 16 * c.level + 128 * c.slot + 4096 * c.a + 262144 * c.b +
    16777216 * c.bits + 134217728 * c.cut

def layout (mask : Nat) : List Cell :=
  (List.range 10).flatMap fun row =>
    (List.range 5).flatMap fun k => (List.range (lanes k)).map (cell mask row k)

def schedule (mask : Nat) := (layout mask).map Cell.encode

theorem leaf_inputs (mask r j : Nat) (hj : j < lanes 0) :
    let c := cell mask r 0 j
    c.a = 4 * j ∧ c.b = c.a ∧ c.a + 4 ≤ 64 ∧ c.bits = 3 := by
  change j < 16 at hj
  simp [cell, width]
  omega

theorem adjacent (mask r k j : Nat) (hk : k < 4) (hj : j < lanes (k + 1)) :
    let c := cell mask r (k + 1) j
    c.a = (cell mask r k (2 * j)).slot ∧
    c.b = (cell mask r k (2 * j + 1)).slot ∧
    2 * j + 1 < lanes k ∧ c.b < c.slot ∧ c.bits = width k + 1 := by
  have halves : lanes k = 2 * lanes (k + 1) := by
    have eq : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases eq with rfl|rfl|rfl|rfl <;> decide
  have small : lanes k ≤ 16 := Nat.div_le_self _ _
  simp [cell, base, width]
  omega

theorem terminal (mask r : Nat) :
    let c := cell mask r 4 0
    c.slot = 30 ∧ c.bits = 7 ∧ c.cut = 1 ∧ span 4 = 64 := by
  simp [cell, reg, width, base, lanes, span]

theorem layout_size (mask : Nat) : (schedule mask).length = 310 := by
  have row (r : Nat) : ((List.range 5).flatMap fun k =>
      (List.range (lanes k)).map (cell mask r k)).length = 31 := by
    rw [show List.range 5 = [0,1,2,3,4] by decide]
    simp [lanes]
  simp only [schedule, List.length_map, layout, List.length_flatMap, row]
  decide

theorem wire_bound (mask r k j : Nat) (hr : r < 10) (hk : k < 5) (hj : j < lanes k) :
    (cell mask r k j).encode < 2 ^ 32 := by
  have hreg : reg mask k ≤ 1 := by unfold reg; split <;> omega
  have small : lanes k ≤ 16 := Nat.div_le_self _ _
  simp only [Cell.encode, cell, base, width]
  split <;> omega

def matchesPlan (mask : Nat) (words : List Nat) : Bool :=
  mask < 16 && words == schedule mask

theorem replay {mask : Nat} {words : List Nat} (ok : matchesPlan mask words = true) :
    mask < 16 ∧ words = schedule mask ∧ words.length = 310 := by
  simp only [matchesPlan, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  exact ⟨ok.1, ok.2, ok.2 ▸ layout_size mask⟩

-- The caller supplies conservative whole-kilohertz timing and maximum
-- occupied cells over all routed seeds. Their accuracy is external.
structure Run where
  mask : Nat
  khz : Nat
  cells : Nat
  deriving DecidableEq, Repr

def admissible (area cycles : Nat) (a : Run) : Bool :=
  a.mask < 16 && 0 < a.khz && 0 < a.cells && a.cells ≤ area && latency a.mask ≤ cycles

def prefer (a b : Run) : Bool :=
  if a.khz != b.khz then a.khz > b.khz
  else if a.cells != b.cells then a.cells < b.cells
  else if latency a.mask != latency b.mask then latency a.mask < latency b.mask
  else a.mask < b.mask

def verifies (area cycles : Nat) (xs : List Run) (winner : Run) : Bool :=
  (xs.map Run.mask == List.range 16) && xs.contains winner &&
    admissible area cycles winner &&
    xs.all (fun x => !(admissible area cycles x && prefer x winner))

theorem selection {area cycles : Nat} {xs : List Run} {winner : Run}
    (h : verifies area cycles xs winner = true) :
    xs.map Run.mask = List.range 16 ∧ winner ∈ xs ∧
    winner.cells ≤ area ∧ latency winner.mask ≤ cycles ∧
    ∀ x ∈ xs, admissible area cycles x = true →
      x.khz ≤ winner.khz ∧ (x.khz = winner.khz →
      winner.cells ≤ x.cells ∧ (x.cells = winner.cells →
      latency winner.mask ≤ latency x.mask ∧
      (latency x.mask = latency winner.mask → winner.mask ≤ x.mask))) := by
  simp only [verifies, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
    List.all_eq_true, Bool.not_eq_true'] at h
  have hw := h.1.2
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at hw
  refine ⟨h.1.1.1, h.1.1.2, hw.1.2, hw.2, ?_⟩
  intro x hx ok
  have sound := h.2 x hx
  simp only [ok, Bool.true_and, prefer, bne_iff_ne] at sound
  split at sound
  · simp only [decide_eq_false_iff_not] at sound
    omega
  · split at sound
    · simp only [decide_eq_false_iff_not] at sound
      omega
    · split at sound <;> simp only [decide_eq_false_iff_not] at sound <;> omega

end Sator.TensorEngine
