import Binary64
import TensorPtx
import TensorDriver

/-! Binary64 tensor observations, ordered reductions and storage.
    The engine laws below are arithmetic assumptions. Address and NaN
    classification theorems are independent of those assumptions. -/
namespace Sator.Tensor64
open Tensor Binary64
open TensorBytes (Expr Binary)

def magnitude (x : Bits) := (x &&& 0x7fffffffffffffff).toNat

/-- Compare the integer mask used by the C and PTX emitters against
    the exponent and fraction fields used by the kernel model. -/
theorem nan_test (x : Bits) : magnitude x > 0x7ff0000000000000 ↔ isNaN x := by
  have mag : magnitude x = x.toNat % 2^63 := by
    rw [magnitude, BitVec.toNat_and, show (0x7fffffffffffffff : Bits).toNat = 2^63-1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod ..
  have exp : (x.extractLsb' 52 11).toNat = magnitude x / 2^52 := by
    rw [mag, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    exact (Nat.mod_mul_right_div_self x.toNat (2^52) (2^11)).symm
  have frac : (x.extractLsb' 0 52).toNat = magnitude x % 2^52 := by
    rw [mag, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    exact (Nat.mod_mul_right_mod x.toNat (2^52) (2^11)).symm
  have bound : magnitude x < 2^63 := mag ▸ Nat.mod_lt _ (by decide)
  simp only [isNaN, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, BitVec.toNat_eq,
    exp, frac, show (2047 : BitVec 11).toNat = 2047 by decide, show (0 : BitVec 52).toNat = 0 by decide]
  omega

def publish (x : Bits) := if magnitude x > 0x7ff0000000000000 then canonical else x

theorem publish_eq (x : Bits) : publish x = observe x := by
  simp only [publish, nan_test, observe]

theorem global_bytes {s : Shape} (valid : Valid s) {i j : Nat} (live : s.inside i j) :
    8*s.index i j + 7 < 8*s.area ∧ 8*s.area ≤ 2^27 := by
  have := index_bound live
  have := valid.2.2
  omega

theorem scratch_bytes {pos next : Nat} {s : Shape} (space : reserve pos s.area = some next)
    {i j : Nat} (p : s.inside i j) :
    8*(pos+s.index i j)+7 < 8*next ∧ 8*next ≤ 2^29 := by
  have := reserve_spec space (index_bound p)
  have bound : next ≤ 2^26 := by
    unfold reserve at space
    split at space
    · cases space
      assumption
    · contradiction
  have := index_bound p
  omega

theorem product_tile {x y d : Nat} (hx : x < 32) (hy : y < 8) (hd : d < 2) :
    256*y+8*x+7 < 2048 ∧
    2048 + 256*y + 8*x + 2048*d = 8*(256 + (y+8*d)*32 + x) ∧
    2048 + 256*y + 8*x + 2048*d + 7 < 6144 := by omega

theorem transpose_tile {x y d : Nat} (hx : x < 32) (hy : y < 8) (hd : d < 4) :
    264*y+8*x+2112*d = 8*((y+8*d)*33+x) ∧ 264*y+8*x+2112*d+7 < 8448 ∧
    264*x+8*y+64*d = 8*(x*33+y+8*d) ∧ 264*x+8*y+64*d+7 < 8448 := by omega

open TensorDriver in
theorem allocation {ns : List Nat} (sizes : ∀ n ∈ ns, n ≤ 2^27)
    (arity : ns.length ≤ 512) {scratch : Nat} (work : scratch ≤ 2^29) :
    footprint ns + pad scratch < 2^37 := by
  have total : footprint ns ≤ ns.length * 2^27 := by
    clear arity
    induction ns with
    | nil => simp [footprint]
    | cons n ns ih =>
      have head := sizes n (by simp)
      have tail := ih (fun m hm => sizes m (List.mem_cons_of_mem _ hm))
      change pad n + footprint ns ≤ (ns.length+1)*2^27
      unfold pad
      omega
  have := padding scratch
  omega

theorem staging {inputs : List Nat} {output : Nat}
    (within : ∀ n ∈ inputs, n ≤ 2^27) (ok : output ≤ 2^27) :
    let cap := min (max inputs.sum output) (2^27)
    output ≤ cap ∧ cap ≤ 2^27 ∧ ∀ n ∈ inputs, n ≤ cap := by
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  intro n h
  have bound := within n h
  obtain ⟨l,r,rfl⟩ := List.append_of_mem h
  simp only [List.sum_append, List.sum_cons]
  omega

abbrev Grid := Matrix Bits

structure Engine extends Arithmetic Bits where
  sub : Bits → Bits → Bits

/-- The reference operations take and return observable encodings. An engine
    may produce any NaN payload internally, but must respect this quotient. -/
structure Strict (spec impl : Engine) : Prop where
  zero : observe impl.zero = spec.zero
  add : ∀ x y, observe (impl.add x y) = spec.add (observe x) (observe y)
  sub : ∀ x y, observe (impl.sub x y) = spec.sub (observe x) (observe y)
  mul : ∀ x y, observe (impl.mul x y) = spec.mul (observe x) (observe y)
  relu : ∀ x, observe (impl.relu x) = spec.relu (observe x)

def canon (a : Grid) : Grid := fun i j => observe (a i j)

theorem fold (f g : Bits → Nat → Bits) (h : ∀ v i, observe (f v i) = g (observe v) i)
    (xs : List Nat) (init : Bits) :
    observe (xs.foldl f init) = xs.foldl g (observe init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons k ks ih => simp only [List.foldl_cons, ih, h]

def reduction (gpu : Bool) (step : Bits → Nat → Bits) (z : Bits) (n : Nat) :=
  if gpu then (List.range' (n/4*4) (n%4)).foldl step (TensorPtx.four step z (n/4))
  else (List.range n).foldl step z

theorem reduction_eq (gpu : Bool) (step : Bits → Nat → Bits) (z : Bits) (n : Nat) :
    reduction gpu step z n = (List.range n).foldl step z := by
  simp [reduction, TensorPtx.sum_order]

def summed (gpu : Bool) (e : Engine) (rows : Bool) (n : Nat) (a : Grid) : Grid :=
  fun i j => reduction gpu (fun z t => e.add z (if rows then a t j else a i t)) e.zero n

variable {spec impl : Engine}

theorem sum_same (h : Strict spec impl) (gpu rows : Bool) (n : Nat) (a : Grid) :
    canon (summed gpu impl rows n a) = summed false spec rows n (canon a) := by
  funext i j
  simp only [canon, summed, reduction_eq]
  rw [← h.zero]
  apply fold
  intro v t
  cases rows <;> exact h.add _ _

def gemm (gpu : Bool) (e : Engine) (k : Nat) (a b : Grid)
    (bias : Option (Shape × Grid)) (act : Bool) : Grid :=
  if gpu then fused e.toArithmetic k a b bias act
  else fun i j => finish e.toArithmetic bias act i j (product e.toArithmetic k a b i j)

theorem gemm_same (h : Strict spec impl) (gpu : Bool) (k : Nat) (a b : Grid)
    (bias : Option (Shape × Grid)) (act : Bool) :
    canon (gemm gpu impl k a b bias act) =
      gemm false spec k (canon a) (canon b) (bias.map fun (s,z) => (s, canon z)) act := by
  have prod : ∀ i j, observe (product impl.toArithmetic k a b i j) =
      product spec.toArithmetic k (canon a) (canon b) i j := by
    intro i j
    unfold product
    rw [← h.zero]
    apply fold
    intro v t
    simp only [dotStep, h.add, h.mul, canon]
  funext i j
  cases bias <;> cases act <;> simp [gemm, product_epilogue, finish, canon, h.relu, h.add, prod]

def binary (e : Engine) : Binary → Bits → Bits → Bits
  | .add => e.add
  | .sub => e.sub
  | .mul => e.mul

def eval (gpu : Bool) (e : Engine) (env : Nat → Grid) : Expr → Grid
  | .input id => env id
  | .zip op sa sb a b => fun i j =>
    binary e op (eval gpu e env a (axis sa.rows i) (axis sa.cols j))
                (eval gpu e env b (axis sb.rows i) (axis sb.cols j))
  | .transpose x => fun i j => eval gpu e env x j i
  | .relu x => fun i j => e.relu (eval gpu e env x i j)
  | .sum rows n x => summed gpu e rows n (eval gpu e env x)
  | .matmul k act x y => gemm gpu e k (eval gpu e env x) (eval gpu e env y) none act
  | .affine k act s x y z => gemm gpu e k (eval gpu e env x) (eval gpu e env y)
      (some (s, eval gpu e env z)) act

theorem eval_eq (h : Strict spec impl) (gpu : Bool) (env : Nat → Grid) (x : Expr) :
    canon (eval gpu impl env x) = eval false spec (fun n => canon (env n)) x := by
  induction x with
  | input id => rfl
  | zip op sa sb a b ia ib =>
    simp only [eval, ← ia, ← ib]
    funext i j
    cases op <;> simp only [canon, binary, h.add, h.sub, h.mul]
  | transpose x ih => funext i j; simp only [eval, ← ih, canon]
  | relu x ih => funext i j; simp only [eval, ← ih, canon, h.relu]
  | sum rows n x ih => simp only [eval, sum_same h, ih]
  | matmul k act x y ix iy => simp only [eval, gemm_same h, ix, iy, Option.map]
  | affine k act s x y z ix iy iz => simp only [eval, gemm_same h, ix, iy, iz, Option.map]

def run (s : Shape) (gpu : Bool) (e : Engine) (env : Nat → Grid) (x : Expr) : List Bits :=
  (List.range s.area).map fun p => publish (eval gpu e env x (p/s.cols) (p%s.cols))

theorem outputs_equal {left right : Engine} (l : Strict spec left) (r : Strict spec right)
    (s : Shape) (tl tr : Bool) (env : Nat → Grid) (x : Expr) :
    run s tl left env x = run s tr right env x := by
  have eq := (eval_eq l tl env x).trans (eval_eq r tr env x).symm
  unfold run
  apply List.map_congr_left
  intro p _
  simp only [publish_eq]
  exact congrFun (congrFun eq _) _

end Sator.Tensor64

#print axioms Sator.Tensor64.nan_test
#print axioms Sator.Tensor64.scratch_bytes
#print axioms Sator.Tensor64.outputs_equal
