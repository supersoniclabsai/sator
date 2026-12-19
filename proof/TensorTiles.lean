import TensorNative

/-! CPU tiles group independent output cells. The inner reduction visits
    every live term once, in the original order, without padding a tail. -/
namespace Sator.TensorTiles
open Tensor

def extent (size first width : Nat) := min width (size - first)

theorem coverage {s : Shape} {i j h w : Nat} (inside : s.inside i j)
    (rows : 0 < h) (cols : 0 < w) :
    i % h < extent s.rows (i / h * h) h ∧ j % w < extent s.cols (j / w * w) w ∧
    i / h * h + i % h = i ∧ j / w * w + j % w = j := by
  obtain ⟨_, r, ri⟩ := chunk_cover h i s.rows rows inside.1
  obtain ⟨_, c, cj⟩ := chunk_cover w j s.cols cols inside.2
  exact ⟨r, c, ri, cj⟩

theorem tail {n w : Nat} (pos : 0 < w) :
    n / w * w + n % w = n ∧ n % w < w ∧
    extent n (n / w * w) w = n % w := by
  have h := Nat.div_add_mod' n w
  have k := Nat.mod_lt n pos
  exact ⟨h, k, by unfold extent; omega⟩

/-- A group of consecutive inner terms can share loads. Concatenate full
    groups in increasing order and run the short suffix exactly once. -/
def groups (width : Nat) : Nat → List Nat
  | 0 => []
  | t+1 => groups width t ++ List.range' (t*width) width

theorem group_order (width count : Nat) :
    groups width count = List.range' 0 (count*width) := by
  induction count with
  | zero => simp [groups]
  | succ n ih =>
    rw [groups, ih, Nat.succ_mul]
    simpa using List.range'_append_1 (s := 0) (m := n*width) (n := width)

theorem grouped_terms (width depth : Nat) :
    groups width (depth/width) ++ List.range' (depth/width*width) (depth%width) =
      List.range depth := by
  rw [group_order, List.range_eq_range']
  have h := List.range'_append_1 (s := 0) (m := depth/width*width) (n := depth%width)
  rw [Nat.zero_add, Nat.div_add_mod'] at h
  exact h

theorem group_bound {width depth block slot : Nat}
    (full : block < depth/width) (inside : slot < width) : block*width+slot < depth := by
  have stop := Nat.mul_le_mul_right width full
  have last := Nat.div_mul_le_self depth width
  rw [Nat.succ_mul] at stop
  omega

theorem live {s : Shape} {r c h w u v : Nat}
    (row : u < extent s.rows r h) (col : v < extent s.cols c w) :
    s.inside (r+u) (c+v) := by
  unfold extent at *
  constructor <;> omega

/-- The final slice may be short. No read extends into the next row. -/
theorem contiguous {s : Shape} {i start n : Nat} (row : i < s.rows)
    (first : start < s.cols) :
    s.index i start + extent s.cols start n ≤ s.index (i+1) 0 ∧
    s.index (i+1) 0 ≤ s.area := by
  constructor
  · simp only [Shape.index, Nat.succ_mul, extent]
    omega
  · simpa [Shape.index, Shape.area] using Nat.mul_le_mul_right s.cols row

theorem addresses {x weights dst : Shape} {r c h w u v k : Nat}
    (productOk : matmul x weights = some dst)
    (row : u < extent dst.rows r h) (col : v < extent dst.cols c w) (term : k < x.cols) :
    x.index (r+u) k < x.area ∧ weights.index k (c+v) < weights.area ∧
    dst.index (r+u) (c+v) < dst.area := by
  have cell := live (s := dst) row col
  obtain ⟨a,b⟩ := (matmul_spec productOk).2.2.2 _ _ _ cell term
  exact ⟨index_bound a, index_bound b, index_bound cell⟩

theorem bias_address {s dst : Shape} {i j : Nat} (vb : Valid s) (vd : Valid dst)
    (bias : broadcast dst s = some dst) (cell : dst.inside i j) :
    i * s.index (axis s.rows 1) 0 + j * axis s.cols 1 < s.area := by
  rw [TensorNative.stride]
  exact (broadcast_reads vd vb bias cell).2.2

theorem accumulator {height width i j : Nat} (size : height * width ≤ 1024)
    (row : i < height) (col : j < width) :
    i*width+j < 1024 ∧ 4*(height*width) ≤ 4096 ∧ 8*(height*width) ≤ 8192 := by
  have pos : i*width+j < height*width :=
    index_bound (s := ⟨height,width⟩) (i := i) (j := j) ⟨row,col⟩
  omega

/-- Different row blocks or column tiles cannot claim the same word.
    The height can also be the width of a whole worker assignment. -/
theorem unique {s : Shape} {h w p q r c a b u v : Nat}
    (left : s.inside (p*h+a) (q*w+b)) (right : s.inside (r*h+u) (c*w+v))
    (ha : a < h) (hb : b < w) (hu : u < h) (hv : v < w)
    (same : s.index (p*h+a) (q*w+b) = s.index (r*h+u) (c*w+v)) :
    p = r ∧ q = c ∧ a = u ∧ b = v := by
  obtain ⟨hp,hr,eq⟩ := TensorNative.unique_owner left right ha hu same
  obtain ⟨s₁,s₂⟩ := chunk_unique w q b _ hb eq
  obtain ⟨t₁,t₂⟩ := chunk_unique w c v _ hv rfl
  exact ⟨hp, s₁.symm.trans t₁, hr, s₂.symm.trans t₂⟩

theorem read_write_disjoint {src dst : Shape} {x y i j u v : Nat}
    (apart : ¬overlaps x src.area y dst.area)
    (read : src.inside i j) (write : dst.inside u v) :
    x + src.index i j ≠ y + dst.index u v := by
  have a := index_bound read
  have b := index_bound write
  intro eq
  apply apart
  exact (overlap_spec _ _ _ _ (Nat.zero_lt_of_lt a) (Nat.zero_lt_of_lt b)).mpr
    ⟨_, _, a, b, eq⟩

variable {α : Type}

theorem grouped_fold (step : α → Nat → α) (init : α) (width depth : Nat) :
    (List.range' (depth/width*width) (depth%width)).foldl step
      ((groups width (depth/width)).foldl step init) =
    (List.range depth).foldl step init := by
  rw [← List.foldl_append, grouped_terms]

def advance (ops : Arithmetic α) (x weights : Matrix α) (i j rows cols : Nat)
    (sums : Matrix α) (k : Nat) : Matrix α :=
  fun r c => if r < rows ∧ c < cols then
               dotStep ops x weights (i+r) (j+c) (sums r c) k
             else sums r c

/-- Projecting one live lane commutes with the entire schedule. No law
    of arithmetic and no permutation of the reduction indices is used. -/
theorem lane (ops : Arithmetic α) (x weights : Matrix α)
    (i j rows cols r c : Nat) (row : r < rows) (col : c < cols)
    (terms : List Nat) (sums : Matrix α) :
    terms.foldl (advance ops x weights i j rows cols) sums r c =
      terms.foldl (dotStep ops x weights (i+r) (j+c)) (sums r c) := by
  induction terms generalizing sums with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    simp only [advance, row, col, and_self, ite_true]

def result (ops : Arithmetic α) (x weights : Matrix α)
    (bias : Option (Shape × Matrix α)) (act : Bool) (depth i j rows cols r c : Nat) :=
  let sums := (List.range depth).foldl (advance ops x weights i j rows cols)
    (fun _ _ => ops.zero)
  finish ops bias act (i+r) (j+c) (sums r c)

theorem ordered (ops : Arithmetic α) (x weights : Matrix α)
    (bias : Option (Shape × Matrix α)) (act : Bool) (depth i j rows cols r c : Nat)
    (row : r < rows) (col : c < cols) :
    result ops x weights bias act depth i j rows cols r c =
      finish ops bias act (i+r) (j+c) (product ops depth x weights (i+r) (j+c)) := by
  dsimp only [result, product]
  rw [lane _ _ _ _ _ _ _ _ _ row col]

/-- Strict engines agree on observable binary32 words. A NaN payload
    may vary within an intermediate buffer. -/
theorem binary32 {spec native reference : TensorBytes.Engine}
    (a : TensorBytes.Strict spec native) (b : TensorBytes.Strict spec reference)
    {x w x' w' : TensorBytes.Grid} (hx : TensorBytes.Related x x')
    (hw : TensorBytes.Related w w') {bias other : TensorBytes.Bias}
    (hb : TensorBytes.MatchBias bias other) (act : Bool) (depth i j rows cols r c : Nat)
    (row : r < rows) (col : c < cols) :
    TensorBytes.Same (result native.toArithmetic x w bias act depth i j rows cols r c)
      (TensorBytes.gemm false reference depth x' w' other act (i+r) (j+c)) := by
  rw [ordered _ _ _ _ _ _ _ _ _ _ _ _ row col]
  exact TensorBytes.gemm_same a b hx hw hb false false depth act (i+r) (j+c)

theorem binary64 {spec native : Tensor64.Engine} (strict : Tensor64.Strict spec native)
    (x w : Tensor64.Grid) (bias : Option (Shape × Tensor64.Grid)) (act : Bool)
    (depth i j rows cols r c : Nat) (row : r < rows) (col : c < cols) :
    Binary64.observe (result native.toArithmetic x w bias act depth i j rows cols r c) =
      Tensor64.gemm false spec depth (Tensor64.canon x) (Tensor64.canon w)
        (bias.map fun (s,z) => (s, Tensor64.canon z)) act (i+r) (j+c) := by
  rw [ordered _ _ _ _ _ _ _ _ _ _ _ _ row col]
  exact congrFun (congrFun (Tensor64.gemm_same strict false depth x w bias act) (i+r)) (j+c)

#print axioms coverage
#print axioms tail
#print axioms group_order
#print axioms grouped_terms
#print axioms group_bound
#print axioms grouped_fold
#print axioms live
#print axioms contiguous
#print axioms addresses
#print axioms bias_address
#print axioms accumulator
#print axioms unique
#print axioms read_write_disjoint
#print axioms lane
#print axioms ordered
#print axioms binary32
#print axioms binary64
end Sator.TensorTiles
