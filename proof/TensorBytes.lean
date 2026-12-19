import Tensor

/-!
A tensor method publishes one canonical binary32 word per logical element.
The model allows different intermediate NaN payloads, while requiring the
same strict operations on non-NaNs. Arithmetic is an explicit premise.
-/
namespace Sator.TensorBytes
open Sator.Tensor

abbrev Word := BitVec 32
def nan : Word := 0x7fc00000
def magnitude (x : Word) : Nat := (x &&& 0x7fffffff).toNat
def IsNaN (x : Word) : Prop :=
  magnitude x / 2^23 = 255 ∧ magnitude x % 2^23 ≠ 0

def normalize (x : Word) : Word :=
  if magnitude x > 0x7f800000 then nan else x

theorem magnitude_bits (x : Word) : magnitude x = x.toNat % 2^31 := by
  rw [magnitude, BitVec.toNat_and, show (0x7fffffff : Word).toNat = 2^31-1 by decide]
  exact Nat.and_two_pow_sub_one_eq_mod ..

theorem nan_test (x : Word) : magnitude x > 0x7f800000 ↔ IsNaN x := by
  have bound : magnitude x < 2^31 := by
    rw [magnitude_bits]
    exact Nat.mod_lt _ (by decide)
  unfold IsNaN
  omega

theorem nan_output {x : Word} (h : IsNaN x) : normalize x = nan :=
  ite_eq_left ((nan_test x).mpr h)

theorem preserve {x : Word} (h : ¬IsNaN x) : normalize x = x :=
  ite_eq_right (fun gt => h ((nan_test x).mp gt))

theorem preserve_zero_infinity :
    normalize 0 = 0 ∧ normalize 0x80000000 = 0x80000000 ∧
    normalize 0x7f800000 = 0x7f800000 ∧ normalize 0xff800000 = 0xff800000 := by
  decide

theorem preserve_subnormal {x : Word} (h : magnitude x < 2^23) : normalize x = x :=
  ite_eq_right (by omega)

@[simp] theorem normalize_idempotent (x : Word) :
    normalize (normalize x) = normalize x := by
  by_cases h : IsNaN x
  · rw [nan_output h]
    decide
  · simp only [preserve h]

def Same (x y : Word) : Prop := normalize x = normalize y

theorem same_iff (x y : Word) : Same x y ↔ x = y ∨ (IsNaN x ∧ IsNaN y) := by
  have hn : IsNaN nan := by unfold IsNaN; decide
  unfold Same
  by_cases hx : IsNaN x <;> by_cases hy : IsNaN y
  · simp [nan_output hx, nan_output hy, hx, hy]
  · rw [nan_output hx, preserve hy]
    grind
  · rw [preserve hx, nan_output hy]
    grind
  · simp [preserve hx, preserve hy, hx, hy]

/-- The additional operation needed for broadcast subtraction. -/
structure Engine extends Arithmetic Word where
  sub : Word → Word → Word

/-- Each operation agrees with a common specification on canonical inputs.
    A result NaN can have any sign, quiet bit and nonzero payload field.
    No intermediate normalization is required of the executable engine. -/
structure Strict (spec impl : Engine) : Prop where
  zero : impl.zero = 0
  add : ∀ x y, normalize (impl.add x y) = normalize (spec.add (normalize x) (normalize y))
  sub : ∀ x y, normalize (impl.sub x y) = normalize (spec.sub (normalize x) (normalize y))
  mul : ∀ x y, normalize (impl.mul x y) = normalize (spec.mul (normalize x) (normalize y))
  relu : ∀ x, normalize (impl.relu x) = normalize (spec.relu (normalize x))

inductive Binary where
  | add | sub | mul

def binary (e : Engine) : Binary → Word → Word → Word
  | .add => e.add
  | .sub => e.sub
  | .mul => e.mul

variable {spec left right : Engine}

theorem binary_same (l : Strict spec left) (r : Strict spec right) (op : Binary)
    {a b x y : Word} (ha : Same a x) (hb : Same b y) :
    Same (binary left op a b) (binary right op x y) := by
  unfold Same at *
  cases op
  · rw [binary, binary, l.add, r.add, ha, hb]
  · rw [binary, binary, l.sub, r.sub, ha, hb]
  · rw [binary, binary, l.mul, r.mul, ha, hb]

theorem relu_same (l : Strict spec left) (r : Strict spec right)
    {a b : Word} (h : Same a b) : Same (left.relu a) (right.relu b) := by
  unfold Same at *
  rw [l.relu, r.relu, h]

theorem ordered (f g : Word → Nat → Word) (step : ∀ a b k, Same a b → Same (f a k) (g b k))
    (indices : List Nat) {a b : Word} (h : Same a b) :
    Same (indices.foldl f a) (indices.foldl g b) := by
  induction indices generalizing a b with
  | nil => exact h
  | cons k ks ih => exact ih (step a b k h)

abbrev Grid := Matrix Word
abbrev Inputs := Nat → Grid
def Related (a b : Grid) := ∀ i j, Same (a i j) (b i j)

theorem product_same (l : Strict spec left) (r : Strict spec right)
    {a b x y : Grid} (ha : Related a x) (hb : Related b y) (k : Nat) :
    Related (product left.toArithmetic k a b) (product right.toArithmetic k x y) := by
  intro i j
  apply ordered
  · intro u v t h
    exact binary_same l r .add h (binary_same l r .mul (ha i t) (hb t j))
  · simp [Same, l.zero, r.zero]

abbrev Bias := Option (Shape × Grid)
inductive MatchBias : Bias → Bias → Prop where
  | absent : MatchBias none none
  | values (s : Shape) {a b : Grid} : Related a b → MatchBias (some (s,a)) (some (s,b))

theorem finish_same (l : Strict spec left) (r : Strict spec right)
    {m n : Bias} (bias : MatchBias m n) (act : Bool) (i j : Nat)
    {a b : Word} (h : Same a b) :
    Same (finish left.toArithmetic m act i j a) (finish right.toArithmetic n act i j b) := by
  cases bias with
  | absent =>
    cases act
    · exact h
    · exact relu_same l r h
  | values s hm =>
    have e := binary_same l r .add h (hm (axis s.rows i) (axis s.cols j))
    cases act
    · exact e
    · exact relu_same l r e

def gemm (tiled : Bool) (e : Engine) (k : Nat) (a b : Grid) (bias : Bias) (act : Bool) : Grid :=
  if tiled then fused e.toArithmetic k a b bias act else
    fun i j => finish e.toArithmetic bias act i j (product e.toArithmetic k a b i j)

theorem gemm_same (l : Strict spec left) (r : Strict spec right)
    {a b x y : Grid} (ha : Related a x) (hb : Related b y)
    {m n : Bias} (bias : MatchBias m n) (tl tr : Bool) (k : Nat) (act : Bool) :
    Related (gemm tl left k a b m act) (gemm tr right k x y n act) := by
  simp only [gemm, product_epilogue, ite_self]
  intro i j
  exact finish_same l r bias act i j (product_same l r ha hb k i j)

def summed (e : Engine) (rows : Bool) (extent : Nat) (a : Grid) : Grid :=
  fun i j => (List.range extent).foldl
    (fun acc t => e.add acc (if rows then a t j else a i t)) e.zero

theorem sum_same (l : Strict spec left) (r : Strict spec right)
    {a b : Grid} (ha : Related a b) (rows : Bool) (extent : Nat) :
    Related (summed left rows extent a) (summed right rows extent b) := by
  intro i j
  apply ordered
  · intro u v k h
    cases rows
    · exact binary_same l r .add h (ha i k)
    · exact binary_same l r .add h (ha k j)
  · simp [Same, l.zero, r.zero]

/-- Expressions model the scheduled tensor operations after checked shape
    elaboration. Read-only sharing can be expressed by repeated subtrees. -/
inductive Expr where
  | input (id : Nat)
  | zip (op : Binary) (sa sb : Shape) (a b : Expr)
  | transpose (x : Expr)
  | relu (x : Expr)
  | sum (rows : Bool) (extent : Nat) (x : Expr)
  | matmul (k : Nat) (act : Bool) (x y : Expr)
  | affine (k : Nat) (act : Bool) (s : Shape) (x y z : Expr)

def eval (tiled : Bool) (e : Engine) (env : Inputs) : Expr → Grid
  | .input id => env id
  | .zip op sa sb a b => fun i j =>
    binary e op (eval tiled e env a (axis sa.rows i) (axis sa.cols j))
                (eval tiled e env b (axis sb.rows i) (axis sb.cols j))
  | .transpose x => fun i j => eval tiled e env x j i
  | .relu x => fun i j => e.relu (eval tiled e env x i j)
  | .sum rows n x => summed e rows n (eval tiled e env x)
  | .matmul k act x y => gemm tiled e k (eval tiled e env x) (eval tiled e env y) none act
  | .affine k act s x y z => gemm tiled e k (eval tiled e env x) (eval tiled e env y)
      (some (s, eval tiled e env z)) act

theorem eval_same (l : Strict spec left) (r : Strict spec right)
    (tl tr : Bool) (env : Inputs) (e : Expr) :
    Related (eval tl left env e) (eval tr right env e) := by
  induction e with
  | input id => intro i j; exact Eq.refl _
  | zip op sa sb a b ia ib =>
    intro i j
    exact binary_same l r op (ia _ _) (ib _ _)
  | transpose x ih => intro i j; exact ih j i
  | relu x ih => intro i j; exact relu_same l r (ih i j)
  | sum rows n x ih => exact sum_same l r ih rows n
  | matmul k act x y ix iy => exact gemm_same l r ix iy .absent tl tr k act
  | affine k act s x y z ix iy iz => exact gemm_same l r ix iy (.values s iz) tl tr k act

def run (s : Shape) (tiled : Bool) (e : Engine) (env : Inputs) (x : Expr) : List Word :=
  (List.range s.area).map (fun p =>
    normalize (eval tiled e env x (p / s.cols) (p % s.cols)))

theorem outputs_equal {spec rust c cuda : Engine} (hr : Strict spec rust)
    (hc : Strict spec c) (hg : Strict spec cuda) (s : Shape) (env : Inputs) (e : Expr) :
    run s false rust env e = run s false c env e ∧
    run s false rust env e = run s true cuda env e := by
  constructor
  · exact List.map_congr_left (fun _ _ => eval_same hr hc false false env e _ _)
  · exact List.map_congr_left (fun _ _ => eval_same hr hg false true env e _ _)

theorem encoded_equal {spec rust c cuda : Engine} (hr : Strict spec rust)
    (hc : Strict spec c) (hg : Strict spec cuda) (s : Shape) (env : Inputs) (e : Expr)
    (bytes : Word → List Nat) :
    (run s false rust env e).flatMap bytes = (run s false c env e).flatMap bytes ∧
    (run s false rust env e).flatMap bytes = (run s true cuda env e).flatMap bytes := by
  obtain ⟨a,b⟩ := outputs_equal hr hc hg s env e
  exact ⟨congrArg (List.flatMap bytes) a, congrArg (List.flatMap bytes) b⟩

/-! # Observing the launch -/
theorem length (s : Shape) (tiled : Bool) (e : Engine) (env : Inputs) (x : Expr) :
    (run s tiled e env x).length = s.area := by simp [run]

theorem row_value {s : Shape} {i j : Nat} (inside : s.inside i j)
    (tiled : Bool) (e : Engine) (env : Inputs) (x : Expr) :
    (run s tiled e env x)[s.index i j]'(by rw [length]; exact index_bound inside) =
      normalize (eval tiled e env x i j) := by
  simp [run, (to_coordinates inside).1, (to_coordinates inside).2]

theorem linear_owner {p n : Nat} (h : p < n) :
    p / 256 < (n+255)/256 ∧ p % 256 < 256 ∧
    p/256 * 256 + p%256 = p ∧
    ∀ block lane, lane < 256 → block*256 + lane = p → block = p/256 ∧ lane = p%256 := by
  refine ⟨by omega,by omega,by omega,?_⟩
  intro block lane valid addr
  omega

theorem identity_writer {s : Shape} {i j : Nat} (h : s.inside i j)
    (e : Engine) (env : Inputs) (id : Nat) :
    s.index i j / 256 < (s.area + 255) / 256 ∧
    (run s true e env (.input id))[s.index i j]'(by rw [length]; exact index_bound h) =
      normalize (env id i j) := by
  exact ⟨(linear_owner (index_bound h)).1, row_value h true e env (.input id)⟩

theorem tiled_writer {s : Shape} {i j : Nat} (h : s.inside i j)
    (e : Engine) (env : Inputs) (x : Expr) :
    ∃ block ty tx, block < tiles s.rows * tiles s.cols ∧ ty < 16 ∧ tx < 16 ∧
      (run s true e env x)[s.index i j]'(by rw [length]; exact index_bound h) =
        normalize (eval true e env x (block / tiles s.cols * 16 + ty) (block % tiles s.cols * 16 + tx)) ∧
      ∀ b y z, y < 16 → z < 16 → b / tiles s.cols * 16 + y = i →
        b % tiles s.cols * 16 + z = j → b = block ∧ y = ty ∧ z = tx := by
  obtain ⟨block,ty,tx,hb,hy,hx,row,col⟩ := launch_covers h
  refine ⟨block,ty,tx,hb,hy,hx,?_,?_⟩
  · rw [row,col]
    exact row_value h true e env x
  · intro b y z iy iz r c
    exact unique_writer (s := s) iz iy hx hy (by rw [r,c]; exact h)
      (by rw [row,col]; exact h) (by rw [r,c,row,col])

#print axioms nan_test
#print axioms nan_output
#print axioms preserve
#print axioms preserve_zero_infinity
#print axioms preserve_subnormal
#print axioms normalize_idempotent
#print axioms same_iff
#print axioms product_same
#print axioms gemm_same
#print axioms eval_same
#print axioms outputs_equal
#print axioms encoded_equal
#print axioms row_value
#print axioms linear_owner
#print axioms identity_writer
#print axioms tiled_writer
end Sator.TensorBytes
