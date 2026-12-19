import Std

/-!
Checked, contiguous rank-two geometry. Strict kernels keep IEEE operations
abstract and preserve their exact order, including the last partial tile.
-/
namespace Sator.Tensor

structure Shape where
  rows : Nat
  cols : Nat
  deriving DecidableEq

def Shape.area (s : Shape) : Nat := s.rows * s.cols
def Shape.index (s : Shape) (i j : Nat) : Nat := i * s.cols + j
def Shape.inside (s : Shape) (i j : Nat) : Prop := i < s.rows ∧ j < s.cols
abbrev Valid (s : Shape) : Prop :=
  0 < s.rows ∧ 0 < s.cols ∧ s.area ≤ 2 ^ 24

def checked (s : Shape) : Option Shape := if Valid s then some s else none

theorem checked_spec (s t : Shape) : checked s = some t ↔ s = t ∧ Valid s := by
  by_cases h : Valid s <;> simp [checked, h, and_comm]

theorem index_bound {s : Shape} {i j : Nat} (h : s.inside i j) :
    s.index i j < s.area := by
  have step : i * s.cols + j < (i + 1) * s.cols := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left h.2 _
  exact Nat.lt_of_lt_of_le step (Nat.mul_le_mul_right s.cols h.1)

theorem byte_bound {s : Shape} (ok : Valid s) {i j : Nat} (h : s.inside i j) :
    4 * s.index i j + 3 < 2 ^ 32 := by
  have := Nat.lt_of_lt_of_le (index_bound h) ok.2.2
  omega

theorem to_coordinates {s : Shape} {i j : Nat} (h : s.inside i j) :
    s.index i j / s.cols = i ∧ s.index i j % s.cols = j := by
  constructor
  · rw [Shape.index, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt h.2),
      Nat.div_eq_of_lt h.2, Nat.zero_add]
  · exact Nat.mul_add_mod_of_lt h.2

theorem no_write_alias {s : Shape} {i j r c : Nat}
    (a : s.inside i j) (b : s.inside r c) (same : s.index i j = s.index r c) :
    i = r ∧ j = c := by
  have h := to_coordinates a
  rw [same, (to_coordinates b).1, (to_coordinates b).2] at h
  exact ⟨h.1.symm, h.2.symm⟩

def matmul (a b : Shape) : Option Shape :=
  if a.cols = b.rows then checked ⟨a.rows, b.cols⟩ else none

theorem matmul_spec {a b out : Shape} (h : matmul a b = some out) :
    Valid out ∧ out.rows = a.rows ∧ out.cols = b.cols ∧
    ∀ i j k, out.inside i j → k < a.cols → a.inside i k ∧ b.inside k j := by
  unfold matmul at h
  split at h
  · rename_i dims
    obtain ⟨rfl, valid⟩ := (checked_spec _ _).mp h
    refine ⟨valid, rfl, rfl, ?_⟩
    intro i j k hij hk
    exact ⟨⟨hij.1, hk⟩, ⟨dims ▸ hk, hij.2⟩⟩
  · contradiction

abbrev Compatible (x y : Nat) := x = y ∨ x = 1 ∨ y = 1

def broadcast (a b : Shape) : Option Shape :=
  if Compatible a.rows b.rows ∧ Compatible a.cols b.cols then
    checked ⟨max a.rows b.rows, max a.cols b.cols⟩
  else none

def axis (n i : Nat) := if n = 1 then 0 else i

theorem axis_bound {x y i : Nat} (hx : 0 < x) (hy : 0 < y)
    (h : Compatible x y) (hi : i < max x y) :
    axis x i < x ∧ axis y i < y := by
  unfold axis
  unfold Compatible at h
  split <;> split <;> omega

theorem broadcast_reads {a b out : Shape} (va : Valid a) (vb : Valid b)
    (h : broadcast a b = some out) {i j : Nat} (hij : out.inside i j) :
    Valid out ∧
    a.index (axis a.rows i) (axis a.cols j) < a.area ∧
    b.index (axis b.rows i) (axis b.cols j) < b.area := by
  unfold broadcast at h
  split at h
  · rename_i dims
    obtain ⟨rfl, valid⟩ := (checked_spec _ _).mp h
    have rows := axis_bound va.1 vb.1 dims.1 hij.1
    have cols := axis_bound va.2.1 vb.2.1 dims.2 hij.2
    exact ⟨valid, index_bound ⟨rows.1, cols.1⟩, index_bound ⟨rows.2, cols.2⟩⟩
  · contradiction

theorem transpose_read (s : Shape) {i j : Nat} (h : (Shape.mk s.cols s.rows).inside i j) :
    s.index j i < s.area := index_bound ⟨h.2, h.1⟩

theorem sum_rows_read (s : Shape) {i j k : Nat}
    (h : (Shape.mk 1 s.cols).inside i j) (hk : k < s.rows) :
    s.index k j < s.area := index_bound ⟨hk, h.2⟩

theorem sum_cols_read (s : Shape) {i j k : Nat}
    (h : (Shape.mk s.rows 1).inside i j) (hk : k < s.cols) :
    s.index i k < s.area := index_bound ⟨h.1, hk⟩

/-! ## Workspace and ownership -/

def reserve (pos count : Nat) : Option Nat :=
  if pos + count ≤ 2 ^ 26 then some (pos + count) else none

theorem reserve_spec {pos count next : Nat} (h : reserve pos count = some next)
    {i : Nat} (hi : i < count) :
    pos ≤ pos + i ∧ pos + i < next ∧ 4 * next < 2 ^ 32 := by
  unfold reserve at h
  split at h
  · obtain rfl := Option.some.inj h
    omega
  · contradiction

theorem distinct_regions {base span next i j : Nat} (h : base + span ≤ next)
    (hi : i < span) : base + i ≠ next + j := by omega

/-- Half-open interval overlap using ordered subtraction, with no pointer addition. -/
def overlaps (a na b nb : Nat) : Prop :=
  if a ≤ b then b - a < na else a - b < nb

theorem overlap_spec (a na b nb : Nat) (ha : 0 < na) (hb : 0 < nb) :
    overlaps a na b nb ↔ ∃ i j, i < na ∧ j < nb ∧ a + i = b + j := by
  constructor
  · intro h
    unfold overlaps at h
    split at h
    · exact ⟨b - a, 0, h, hb, by omega⟩
    · exact ⟨0, a - b, ha, h, by omega⟩
  · rintro ⟨i, j, hi, hj, heq⟩
    unfold overlaps
    split <;> omega

/-! ## Work distribution -/

def tiles (n : Nat) : Nat := (n + 15) / 16

theorem tile_cover {i n : Nat} (h : i < n) :
    i / 16 < tiles n ∧ i % 16 < 16 ∧ i / 16 * 16 + i % 16 = i := by
  unfold tiles
  omega

theorem unique_tile {a b x y : Nat} (hx : x < 16) (hy : y < 16)
    (same : a * 16 + x = b * 16 + y) : a = b ∧ x = y := by omega

theorem grid_bound (s : Shape) (vs : Valid s) :
    tiles s.rows * tiles s.cols ≤ 2 ^ 24 := by
  apply Nat.le_trans _ vs.2.2
  unfold Shape.area tiles
  apply Nat.mul_le_mul <;> omega

theorem launch_covers {s : Shape} {i j : Nat} (h : s.inside i j) :
    ∃ block ty tx, block < tiles s.rows * tiles s.cols ∧ ty < 16 ∧ tx < 16 ∧
      block / tiles s.cols * 16 + ty = i ∧ block % tiles s.cols * 16 + tx = j := by
  obtain ⟨ri, ry, re⟩ := tile_cover h.1
  obtain ⟨ci, cx, ce⟩ := tile_cover h.2
  let grid : Shape := ⟨tiles s.rows, tiles s.cols⟩
  have inGrid : grid.inside (i / 16) (j / 16) := ⟨ri, ci⟩
  obtain ⟨hr, hc⟩ := to_coordinates inGrid
  refine ⟨grid.index (i / 16) (j / 16), i % 16, j % 16, index_bound inGrid, ry, cx, ?_⟩
  change grid.index _ _ / grid.cols * 16 + _ = _ ∧ grid.index _ _ % grid.cols * 16 + _ = _
  rw [hr, hc]
  exact ⟨re, ce⟩

theorem unique_writer {s : Shape} {a b y x v u : Nat}
    (hx : x < 16) (hy : y < 16) (hu : u < 16) (hv : v < 16)
    (ha : s.inside (a / tiles s.cols * 16 + y) (a % tiles s.cols * 16 + x))
    (hb : s.inside (b / tiles s.cols * 16 + v) (b % tiles s.cols * 16 + u))
    (same : s.index (a / tiles s.cols * 16 + y) (a % tiles s.cols * 16 + x) =
      s.index (b / tiles s.cols * 16 + v) (b % tiles s.cols * 16 + u)) :
    a = b ∧ y = v ∧ x = u := by
  obtain ⟨r, c⟩ := no_write_alias ha hb same
  obtain ⟨hr, ry⟩ := unique_tile hy hv r
  obtain ⟨hc, cx⟩ := unique_tile hx hu c
  have h := Nat.div_add_mod a (tiles s.cols)
  rw [hr, hc, Nat.div_add_mod] at h
  exact ⟨h.symm, ry, cx⟩

/-! ## Ordered evaluation and epilogue fusion -/

abbrev Matrix (α : Type) := Nat → Nat → α

variable {α : Type}

/-- Each tile visits exactly its live terms in ascending order. -/
def tileFold (step : α → Nat → α) (initial : α) (size : Nat) : Nat → α
  | 0 => initial
  | t + 1 =>
    let base := t * 16
    let lanes := min 16 (size - base)
    (List.range' base lanes).foldl step (tileFold step initial size t)

theorem fold_progress (step : α → Nat → α) (initial : α) (size t : Nat) :
    tileFold step initial size t =
      (List.range' 0 (min size (t * 16))).foldl step initial := by
  induction t with
  | zero => simp [tileFold]
  | succ t ih =>
    simp only [tileFold, ih, ← List.foldl_append]
    by_cases done : size ≤ t * 16
    · have hn : min size ((t + 1) * 16) = size := by omega
      simp [Nat.sub_eq_zero_of_le done, Nat.min_eq_left done, hn]
    · have first : min size (t * 16) = t * 16 := by omega
      have last : min size ((t + 1) * 16) = t * 16 + min 16 (size - t * 16) := by omega
      have append := List.range'_append_1 (s := 0) (m := t * 16) (n := min 16 (size - t * 16))
      simp only [Nat.zero_add] at append
      rw [first, append, last]

/-- Exact equality for arbitrary operations. No associativity or rounding axiom. -/
theorem tile_order (step : α → Nat → α) (initial : α) (size : Nat) :
    tileFold step initial size (tiles size) = (List.range size).foldl step initial := by
  rw [fold_progress, List.range_eq_range']
  have all : min size (tiles size * 16) = size := by unfold tiles; omega
  rw [all]

structure Arithmetic (α : Type) where
  zero : α
  mul : α → α → α
  add : α → α → α
  relu : α → α

def dotStep (ops : Arithmetic α) (a b : Matrix α) (i j : Nat) (acc : α) (k : Nat) : α :=
  ops.add acc (ops.mul (a i k) (b k j))

def product (ops : Arithmetic α) (k : Nat) (a b : Matrix α) : Matrix α :=
  fun i j => (List.range k).foldl (dotStep ops a b i j) ops.zero

def finish (ops : Arithmetic α) (bias : Option (Shape × Matrix α)) (activation : Bool)
    (i j : Nat) (v : α) : α :=
  let total := match bias with
    | none => v
    | some (s, values) => ops.add v (values (axis s.rows i) (axis s.cols j))
  if activation then ops.relu total else total

def fused (ops : Arithmetic α) (k : Nat) (a b : Matrix α)
    (bias : Option (Shape × Matrix α)) (activation : Bool) : Matrix α :=
  fun i j =>
    let v := tileFold (dotStep ops a b i j) ops.zero k (tiles k)
    finish ops bias activation i j v

/-- Each thread computes the corresponding output cell of a materialized
product followed by an optional broadcast addition and optional activation. -/
theorem product_epilogue (ops : Arithmetic α) (k : Nat) (a b : Matrix α)
    (bias : Option (Shape × Matrix α)) (activation : Bool) :
    fused ops k a b bias activation =
      fun i j => finish ops bias activation i j (product ops k a b i j) := by
  funext i j
  simp only [fused, product, tile_order]

/-- Reading at a singleton axis broadcasts without changing the address.
When the bias does not expand the output, the product read is exactly (i,j). -/
theorem add_bias (a b : Shape) (h : broadcast a b = some a)
    (i j : Nat) (hij : a.inside i j) :
    axis a.rows i = i ∧ axis a.cols j = j ∧
    a.rows = max a.rows b.rows ∧ a.cols = max a.cols b.cols := by
  unfold broadcast at h
  split at h
  · have e := ((checked_spec _ _).mp h).1
    refine ⟨?_, ?_, congrArg Shape.rows e.symm, congrArg Shape.cols e.symm⟩
    · have hi := hij.1
      unfold axis
      split <;> omega
    · have hj := hij.2
      unfold axis
      split <;> omega
  · contradiction

/-- Dividing rows into adjacent contiguous chunks is independent of the
order in which disjoint workers write those chunks. -/
def store (buffer : Nat → α) (index : Nat) (value : α) : Nat → α :=
  fun x => if x = index then value else buffer x

theorem commute_stores (s : Shape) {r c i j : Nat}
    (a : s.inside r c) (b : s.inside i j) (apart : r ≠ i ∨ c ≠ j)
    (out : Nat → α) (x y : α) :
    store (store out (s.index r c) x) (s.index i j) y =
      store (store out (s.index i j) y) (s.index r c) x := by
  have diff : s.index r c ≠ s.index i j := by
    intro eq
    have h := no_write_alias a b eq
    exact apart.elim (fun ne => ne h.1) (fun ne => ne h.2)
  funext q
  by_cases e : q = s.index r c
  · simp [store, e, diff]
  · simp [store, e]

#print axioms broadcast_reads
#print axioms matmul_spec
#print axioms no_write_alias
#print axioms launch_covers
#print axioms unique_writer
#print axioms product_epilogue
#print axioms commute_stores

/-- CPU blocking may use a different width on each axis. The quotient
selects the block and the remainder selects the unique active lane. -/
theorem chunk_cover (width i n : Nat) (pos : 0 < width) (hi : i < n) :
    i / width * width < n ∧ i % width < min width (n - i / width * width) ∧
      i / width * width + i % width = i := by
  have h := Nat.div_add_mod' i width
  have m := Nat.mod_lt i pos
  omega

theorem chunk_unique (width block lane i : Nat) (valid : lane < width)
    (h : block * width + lane = i) :
    i / width = block ∧ i % width = lane := by
  subst i
  exact to_coordinates (s := ⟨block + 1, width⟩) (i := block) (j := lane)
    ⟨Nat.lt_succ_self _, valid⟩

theorem row_split {s : Shape} {first offset limit j : Nat}
    (rangeOk : first + limit ≤ s.rows) (active : offset < limit) (col : j < s.cols) :
    first * s.cols + (offset * s.cols + j) < s.area := by
  have h : first + offset < s.rows := by omega
  have b := index_bound (s := s) (i := first + offset) (j := j) ⟨h, col⟩
  simpa [Shape.index, Nat.add_mul, Nat.add_assoc] using b

#print axioms chunk_cover
#print axioms row_split

end Sator.Tensor
