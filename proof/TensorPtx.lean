import TensorBytes

/-! Direct scalar binary32 PTX schedules for the checked tensor graph.
    Each tile keeps two or four independent rows per thread. -/
namespace Sator.TensorPtx
open Sator.Tensor Sator.TensorBytes

def groups (n h : Nat) := (n + (h - 1)) / h

def grid (s : Shape) (h : Nat) : Shape := ⟨groups s.rows h, groups s.cols 32⟩

def row (s : Shape) (h b y d : Nat) :=
  b / groups s.cols 32 * h + y + 8 * d

def col (s : Shape) (b x : Nat) :=
  b % groups s.cols 32 * 32 + x

theorem grid_fits (s : Shape) (v : Valid s) (h : Nat) (mode : h = 16 ∨ h = 32) :
    0 < (grid s h).area ∧ (grid s h).area ≤ 2^24 := by
  have rows := v.1
  have cols := v.2.1
  dsimp only [grid, Shape.area, groups]
  constructor
  · apply Nat.mul_pos <;> rcases mode with rfl | rfl <;> omega
  · apply Nat.le_trans _ v.2.2
    apply Nat.mul_le_mul <;> rcases mode with rfl | rfl <;> omega

/-- Every live coordinate has a unique block, thread and row within that thread.
    The transpose uses the source shape here, then exchanges the output axes. -/
theorem launch {s : Shape} {i j h : Nat} (inside : s.inside i j)
    (mode : h = 16 ∨ h = 32) :
    ∃ b y x d, b < (grid s h).area ∧ y < 8 ∧ x < 32 ∧ d < h/8 ∧
      row s h b y d = i ∧ col s b x = j ∧
      ∀ b' y' x' d', y' < 8 → x' < 32 → d' < h/8 →
        row s h b' y' d' = i → col s b' x' = j →
        b' = b ∧ y' = y ∧ x' = x ∧ d' = d := by
  let g := grid s h
  obtain ⟨ir, jc⟩ := inside
  have ok : g.inside (i/h) (j/32) := by
    dsimp only [g, grid, Shape.inside, groups]
    constructor <;> rcases mode with rfl | rfl <;> omega
  obtain ⟨r, c⟩ := to_coordinates ok
  refine ⟨g.index (i/h) (j/32), i % 8, j % 32, i % h / 8, index_bound ok,
    by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rcases mode with rfl | rfl <;> omega
  · change g.index _ _ / g.cols * h + i % 8 + 8 * (i % h / 8) = i
    rw [r]
    rcases mode with rfl | rfl <;> omega
  · change g.index _ _ % g.cols * 32 + j % 32 = j
    rw [c]
    omega
  · intro b y x d hy hx hd a z
    change b / g.cols * h + y + 8 * d = i at a
    change b % g.cols * 32 + x = j at z
    have ri : b / g.cols = i/h := by rcases mode with rfl | rfl <;> omega
    have cj : b % g.cols = j/32 := by omega
    refine ⟨?_, ?_, by omega, ?_⟩
    · rw [Shape.index, ← ri, ← cj, Nat.mul_comm, Nat.div_add_mod]
    · rcases mode with rfl | rfl <;> omega
    · rcases mode with rfl | rfl <;> omega

/-- Adjacent active lanes address neighboring output words. -/
theorem adjacent (s : Shape) (b i x : Nat) :
    s.index i (col s b (x+1)) = s.index i (col s b x) + 1 := by
  unfold Shape.index col
  omega

/-- A warp loads two half rows from the left matrix into 256 shared words. -/
theorem left_store {x y : Nat} (hx : x < 32) (hy : y < 8) :
    2*y + x/16 < 16 ∧ x%16 < 16 ∧
    (2*y+x/16)*16 + x%16 = y*32 + x ∧ y*32 + x < 256 := by omega

theorem left_source {u k : Nat} (hu : u < 16) (hk : k < 16) :
    ∃ y x, y < 8 ∧ x < 32 ∧ 2*y+x/16 = u ∧ x%16 = k ∧
      ∀ y' x', y' < 8 → x' < 32 → y'*32+x' = u*16+k → y' = y ∧ x' = x := by
  refine ⟨u/2, (u%2)*16+k, by omega, by omega, by omega, by omega, ?_⟩
  intros
  omega

/-- The right tile occupies the following 512 words. -/
theorem right_store {x y d : Nat} (hx : x < 32) (hy : y < 8) (hd : d < 2) :
    256 ≤ 256 + (y+8*d)*32+x ∧ 4 * (256 + (y+8*d)*32+x) + 3 < 3072 := by omega

theorem right_source {x k : Nat} (hx : x < 32) (hk : k < 16) :
    ∃ y d, y < 8 ∧ d < 2 ∧ y+8*d = k ∧
      ∀ y' d' x', y' < 8 → d' < 2 → x' < 32 → (y'+8*d')*32+x' = k*32+x →
        y' = y ∧ d' = d ∧ x' = x := by
  refine ⟨k%8, k/8, by omega, by omega, by omega, ?_⟩
  intros
  omega

theorem live_pair {a b out : Shape} (va : Valid a) (vb : Valid b)
    (dims : matmul a b = some out) {i j k : Nat} (p : out.inside i j) (hk : k < a.cols) :
    4 * a.index i k + 3 < 2^32 ∧ 4 * b.index k j + 3 < 2^32 ∧ 4 * out.index i j + 3 < 2^32 := by
  obtain ⟨vo, _, _, reads⟩ := matmul_spec dims
  obtain ⟨left, right⟩ := reads i j k p hk
  exact ⟨byte_bound va left, byte_bound vb right, byte_bound vo p⟩

theorem broadcast_safe {a b out : Shape} (va : Valid a) (vb : Valid b)
    (dims : broadcast a b = some out) {i j : Nat} (p : out.inside i j) :
    4 * a.index (axis a.rows i) (axis a.cols j) + 3 < 2^32 ∧
    4 * b.index (axis b.rows i) (axis b.cols j) + 3 < 2^32 := by
  obtain ⟨_, left, right⟩ := broadcast_reads va vb dims p
  have := va.2.2
  have := vb.2.2
  omega

/-- Match the emitter's fast paths for whole matrices, scalars and axis vectors. -/
def loadIndex (s out : Shape) (i j : Nat) : Nat :=
  if s = out then out.index i j else
  if s.rows = 1 then (if s.cols = 1 then 0 else j) else
  if s.cols = 1 then i else out.index i j

theorem loaded {s out : Shape} {i j : Nat} (p : out.inside i j)
    (cols : s.cols = out.cols ∨ s.cols = 1) :
    loadIndex s out i j = s.index (axis s.rows i) (axis s.cols j) := by
  unfold loadIndex
  split
  · subst s
    obtain ⟨hi, hj⟩ := p
    have ai : axis out.rows i = i := by unfold axis; split <;> omega
    have aj : axis out.cols j = j := by unfold axis; split <;> omega
    rw [ai, aj]
  · by_cases r : s.rows = 1 <;> by_cases c : s.cols = 1
    · simp [r, c, Shape.index, axis]
    · simp [r, c, Shape.index, axis]
    · simp [r, c, Shape.index, axis]
    · simp only [r, c, Shape.index, axis, ite_false]
      rw [cols.resolve_right c]

theorem both_loaded {a b out : Shape} {i j : Nat} (va : Valid a) (vb : Valid b)
    (p : out.inside i j)
    (dims : broadcast a b = some out) :
    loadIndex a out i j = a.index (axis a.rows i) (axis a.cols j) ∧
    loadIndex b out i j = b.index (axis b.rows i) (axis b.cols j) := by
  unfold broadcast at dims
  split at dims
  · rename_i ok
    obtain ⟨rfl, _⟩ := (checked_spec _ _).mp dims
    have ac := va.2.1
    have bc := vb.2.1
    have c := ok.2
    unfold Compatible at c
    constructor <;> apply loaded p <;> dsimp <;> omega
  · contradiction

/-- Padded shared rows have distinct addresses and occupy 4224 bytes. -/
theorem transposed_slot {u v x y : Nat} (hu : u < 32) (hv : v < 32)
    (hx : x < 32) (hy : y < 32) :
    4 * (u*33+v) + 3 < 4224 ∧
    (u*33+v = x*33+y → u = x ∧ v = y) ∧
    ((u*33+v)%32 = (x*33+v)%32 → u = x) := by omega

theorem transposed_read {s : Shape} {r c y x d : Nat}
    (hy : y < 8) (hx : x < 32) (hd : d < 4)
    (write : (Shape.mk s.cols s.rows).inside (c+y+8*d) (r+x)) :
    ∃ iy ix z, iy < 8 ∧ ix < 32 ∧ z < 4 ∧
      s.inside (r+iy+8*z) (c+ix) ∧
      (iy+8*z)*33+ix = x*33+(y+8*d) ∧
      s.index (r+iy+8*z) (c+ix) = s.index (r+x) (c+y+8*d) := by
  refine ⟨x%8, y+8*d, x/8, by omega, by omega, by omega, ?_, by omega, ?_⟩
  · rw [show r+x%8+8*(x/8) = r+x by omega, ← Nat.add_assoc]
    exact ⟨write.2, write.1⟩
  · rw [show r+x%8+8*(x/8) = r+x by omega, ← Nat.add_assoc]

def trow (s : Shape) (b y d : Nat) := b % groups s.cols 32 * 32 + y + 8*d
def tcol (s : Shape) (b x : Nat) := b / groups s.cols 32 * 32 + x

/-- Each transpose output has its own writer even at the clipped edges. -/
theorem transpose_launch {s : Shape} {i j : Nat}
    (p : (Shape.mk s.cols s.rows).inside i j) :
    ∃ b y x d, b < (grid s 32).area ∧ y < 8 ∧ x < 32 ∧ d < 4 ∧
      trow s b y d = i ∧ tcol s b x = j ∧
      ∀ b' y' x' d', y' < 8 → x' < 32 → d' < 4 →
        trow s b' y' d' = i → tcol s b' x' = j →
        b' = b ∧ y' = y ∧ x' = x ∧ d' = d := by
  have source : s.inside j i := ⟨p.2, p.1⟩
  obtain ⟨b, u, v, z, hb, hu, hv, hz, r, c, uniq⟩ := launch source (Or.inr rfl)
  unfold row at r
  unfold col at c
  unfold trow tcol
  refine ⟨b, v%8, u+8*z, v/8, hb, by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro b' y x d hy hx hd hr hc
  obtain ⟨eqb, equ, eqv, eqz⟩ := uniq b' (x%8) (y+8*d) (x/8)
    (by omega) (by omega) (by omega) (by unfold row; omega) (by unfold col; omega)
  exact ⟨eqb, by omega, by omega, by omega⟩

/-- The two accumulators in a thread follow separate ordered folds. -/
def pairStep (f g : α → Nat → α) (v : α × α) (k : Nat) : α × α :=
  (f v.1 k, g v.2 k)

theorem pair_fold (f g : α → Nat → α) (v : α × α) (ks : List Nat) :
    ks.foldl (pairStep f g) v = (ks.foldl f v.1, ks.foldl g v.2) := by
  induction ks generalizing v with
  | nil => cases v; rfl
  | cons k ks ih => exact ih _

theorem dual (ops : Arithmetic α) (a b : Matrix α) (depth i j : Nat) :
    let f := dotStep ops a b i j
    let g := dotStep ops a b (i+8) j
    tileFold (pairStep f g) (ops.zero,ops.zero) depth (tiles depth) =
      (product ops depth a b i j, product ops depth a b (i+8) j) := by
  dsimp only
  rw [tile_order, pair_fold]
  rfl

theorem epilogue (ops : Arithmetic α) (a b : Matrix α)
    (bias : Option (Shape × Matrix α)) (act : Bool) (depth i j : Nat) :
    let f := dotStep ops a b i j
    let g := dotStep ops a b (i+8) j
    let pair := tileFold (pairStep f g) (ops.zero,ops.zero) depth (tiles depth)
    (finish ops bias act i j pair.1, finish ops bias act (i+8) j pair.2) =
      (fused ops depth a b bias act i j, fused ops depth a b bias act (i+8) j) := by
  dsimp only
  rw [dual, product_epilogue]

theorem inner_tail (depth : Nat) :
    depth/16 * 16 + depth%16 = depth ∧ depth%16 < 16 ∧
    tiles depth = depth/16 + (if depth%16 = 0 then 0 else 1) := by
  unfold tiles
  split <;> omega

/-- An unrolled sum retains the increasing order even when fewer than
    four terms remain. No associative or distributive law is used. -/
def four (step : α → Nat → α) (z : α) : Nat → α
  | 0 => z
  | n+1 =>
    let i := n*4
    let v := four step z n
    step (step (step (step v i) (i+1)) (i+2)) (i+3)

theorem four_steps (step : α → Nat → α) (z : α) (n : Nat) :
    four step z n = (List.range' 0 (n*4)).foldl step z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [four, ih, Nat.succ_mul, ← List.range'_append_1, List.foldl_append, Nat.zero_add]
    rfl

theorem sum_order (step : α → Nat → α) (z : α) (n : Nat) :
    (List.range' (n/4*4) (n%4)).foldl step (four step z (n/4)) =
      (List.range n).foldl step z := by
  rw [four_steps, ← List.foldl_append, List.range_eq_range']
  have append := List.range'_append_1 (s := 0) (m := n/4*4) (n := n%4)
  simp only [Nat.zero_add] at append
  rw [append, show n/4*4+n%4 = n by omega]

theorem temporary {pos next : Nat} {s : Shape} (space : reserve pos s.area = some next)
    {i j : Nat} (p : s.inside i j) :
    4 * (pos + s.index i j) + 3 < 4 * next ∧ 4 * next < 2^32 := by
  obtain ⟨_, bound, size⟩ := reserve_spec space (index_bound p)
  omega

theorem parameters (arity : Nat) (scratch : Bool)
    (ok : arity + 1 + (if scratch then 1 else 0) ≤ 512) :
    8 * (arity + 1 + (if scratch then 1 else 0)) ≤ 4096 := by omega

def publish (v : Word) := if (v &&& 0x7fffffff).toNat > 0x7f800000 then 0x7fc00000 else v

theorem published (v : Word) : publish v = normalize v := rfl

/-- Predicate is the ordered floating-point comparison against zero. -/
def relu (negativeOrZero : Bool) (v : Word) : Word := if negativeOrZero then 0 else v

theorem relu_cases (v : Word) :
    publish (relu true v) = 0 ∧ publish (relu false v) = normalize v :=
  ⟨by change publish 0 = 0; decide, rfl⟩

theorem cell {spec cpu gpu : Engine} (host : Strict spec cpu) (device : Strict spec gpu)
    {s : Shape} {i j : Nat} (p : s.inside i j) (env : Inputs) (e : Expr) :
    publish (eval true gpu env e i j) =
      (run s false cpu env e)[s.index i j]'(by rw [length]; exact index_bound p) := by
  rw [published, row_value p]
  exact (eval_same device host true false env e i j)

theorem linear {s : Shape} {p : Nat} (valid : Valid s) (live : p < s.area) :
    (p/256)*256 + p%256 = p ∧ 4*p+3 < 2^32 ∧
    ∀ b x, x < 256 → b*256+x = p → b = p/256 ∧ x = p%256 := by
  have := valid.2.2
  have h := linear_owner live
  exact ⟨h.2.2.1, by omega, h.2.2.2⟩

#print axioms launch
#print axioms grid_fits
#print axioms adjacent
#print axioms left_store
#print axioms left_source
#print axioms right_store
#print axioms right_source
#print axioms live_pair
#print axioms broadcast_safe
#print axioms both_loaded
#print axioms transposed_slot
#print axioms transposed_read
#print axioms transpose_launch
#print axioms dual
#print axioms epilogue
#print axioms inner_tail
#print axioms sum_order
#print axioms temporary
#print axioms parameters
#print axioms published
#print axioms relu_cases
#print axioms cell
#print axioms linear

end Sator.TensorPtx
