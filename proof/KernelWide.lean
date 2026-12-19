import Binary64

/-! Numeric extensions to checked kernels. This model covers the width rules,
    unsigned and transport semantics. IEEE arithmetic and decimal conversion
    are primitives, without any claim to verify a floating-point unit. -/
namespace Sator.KernelWide

abbrev W := BitVec 32
abbrev D := BitVec 64
abbrev Byte := BitVec 8

inductive Ty where
  | u32 | u64 | f32 | f64 | flag
  deriving DecidableEq

def width : Ty → Nat
  | .u64 | .f64 => 2
  | _ => 1

def compatible (plain : Bool) (source target : Ty) : Bool :=
  source == target || plain && (source == .u32 && target == .u64)

theorem fixed (s t : Ty) : compatible false s t = true ↔ s = t := by
  simp [compatible]

theorem direct {s t : Ty} (ok : compatible true s t = true) :
    s = t ∨ (s = .u32 ∧ t = .u64) := by
  simpa [compatible] using ok

theorem never_narrow (p : Bool) (s t : Ty) (ok : compatible p s t = true) :
    width s ≤ width t := by
  cases p
  · exact Nat.le_of_eq (congrArg width ((fixed s t).mp ok))
  · rcases direct ok with h | ⟨rfl,rfl⟩
    · exact Nat.le_of_eq (congrArg width h)
    · decide

def reinterpret : Ty → Option Ty
  | .u32 => some .f32
  | .f32 => some .u32
  | .u64 => some .f64
  | .f64 => some .u64
  | .flag => none

theorem bit_width {s t : Ty} (ok : reinterpret s = some t) :
    width s = width t ∧ reinterpret t = some s := by
  cases s <;> simp [reinterpret] at ok <;> subst t <;> decide

theorem modular (x y : D) :
    (x + y).toNat = (x.toNat + y.toNat) % 2^64 ∧
    (x - y).toNat = (2^64 - y.toNat + x.toNat) % 2^64 ∧
    (x * y).toNat = (x.toNat * y.toNat) % 2^64 :=
  ⟨BitVec.toNat_add x y, BitVec.toNat_sub x y, BitVec.toNat_mul x y⟩

def division (x y : D) : Option (D × D) :=
  if y = 0 then none else some (x / y, x % y)

theorem division_failure (x y : D) : division x y = none ↔ y = 0 := by
  simp [division]

theorem quotient_remainder (x y q r : D) (ok : division x y = some (q,r)) :
    y ≠ 0 ∧ q.toNat = x.toNat / y.toNat ∧ r.toNat = x.toNat % y.toNat := by
  unfold division at ok
  split at ok
  · contradiction
  · next nz =>
    simp at ok
    rw [← ok.1, ← ok.2]
    exact ⟨nz, BitVec.toNat_udiv, BitVec.toNat_umod⟩

def lo (d : D) : W := BitVec.ofNat 32 d.toNat
def hi (d : D) : W := BitVec.ofNat 32 (d.toNat / 2^32)
def join (l h : W) : D := BitVec.ofNat 64 (l.toNat + 2^32 * h.toNat)

theorem zero_extend (x : W) : (BitVec.ofNat 64 x.toNat).toNat = x.toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := x.isLt
  omega

theorem shift (d : D) : ((lo d) &&& 63).toNat = d.toNat % 64 ∧ d.toNat % 64 < 64 := by
  constructor
  · rw [BitVec.toNat_and, show (63 : W).toNat = 2^6 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, lo, BitVec.toNat_ofNat]
    exact Nat.mod_mod_of_dvd _ (by decide : 2^6 ∣ 2^32)
  · exact Nat.mod_lt _ (by decide)

theorem roundtrip (d : D) : join (lo d) (hi d) = d := by
  apply BitVec.eq_of_toNat_eq
  have bound := d.isLt
  simp only [lo,hi,join,BitVec.toNat_ofNat]
  omega

theorem apart (l h : W) : lo (join l h) = l ∧ hi (join l h) = h := by
  have h₁ := l.isLt
  have h₂ := h.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [lo,hi,join,BitVec.toNat_ofNat] <;> omega

def bytes (x : W) : List Byte :=
  [BitVec.ofNat 8 x.toNat, BitVec.ofNat 8 (x.toNat / 256),
   BitVec.ofNat 8 (x.toNat / 65536), BitVec.ofNat 8 (x.toNat / 16777216)]

def decode (xs : List Byte) : Nat := xs.foldr (fun b acc => b.toNat + 256 * acc) 0

theorem four_bytes (x : W) : decode (bytes x) = x.toNat := by
  have := x.isLt
  simp only [decode,bytes,List.foldr_cons,List.foldr_nil,BitVec.toNat_ofNat]
  omega

theorem eight_bytes (x : D) :
    (bytes (lo x) ++ bytes (hi x)).length = 8 ∧
    decode (bytes (lo x) ++ bytes (hi x)) = x.toNat := by
  constructor
  · rfl
  · have aux (l h : W) : decode (bytes l ++ bytes h) =
        decode (bytes l) + 2^32 * decode (bytes h) := by
      simp only [decode,bytes,List.foldr_cons,List.foldr_nil,List.cons_append,List.nil_append]
      omega
    rw [aux, four_bytes, four_bytes, lo, hi, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := x.isLt
    omega

/-- An unsigned conversion receives the positive truncated magnitude.
    Negative values, zero and NaN have no such magnitude. An overflow
    including positive infinity selects the maximum target value. -/
def clip (n : Nat) (m : Option Nat) := min (m.getD 0) (2^n - 1)

theorem saturation (n : Nat) (m : Option Nat) :
    clip n m < 2^n ∧ (m = none → clip n m = 0) ∧
    (∀ k, m = some k → k < 2^n → clip n m = k) ∧
    (∀ k, m = some k → 2^n ≤ k → clip n m = 2^n - 1) := by
  have pos := Nat.two_pow_pos n
  cases m <;> simp [clip] <;> omega

/-- The binary64 plane layout is also the two-word U64 representation. -/
theorem plane_pair (x : D) : Binary64.devicePair x = (lo x, hi x) := by
  rw [← Binary64.host_pair]
  apply Prod.ext <;> apply BitVec.eq_of_toNat_eq <;>
    simp [Binary64.hostPair,lo,hi,Nat.shiftRight_eq_div_pow]

theorem consumed (x : D) :
    let p := Binary64.devicePair x
    decode (bytes p.1 ++ bytes p.2) = x.toNat := by
  rw [plane_pair]
  exact (eight_bytes x).2

abbrev nan := Binary64.isNaN
abbrev observe := Binary64.observe

theorem canonical (x : D) :
    observe (observe x) = observe x ∧
    (nan x = false → observe x = x) ∧
    (nan x = true → observe x = 0x7ff8000000000000) := by
  refine ⟨Binary64.idempotent x, ?_, ?_⟩
  · intro h; simp [observe, Binary64.observe, ← show nan x = Binary64.isNaN x from rfl, h]
  · intro h; simp [observe, Binary64.observe, ← show nan x = Binary64.isNaN x from rfl, h, Binary64.canonical]

theorem special :
    observe 0x8000000000000000 = 0x8000000000000000 ∧
    observe 1 = 1 ∧ observe 0x7ff0000000000000 = 0x7ff0000000000000 ∧
    observe 0xfff0000000000000 = 0xfff0000000000000 ∧
    observe 0xfff0000000000001 = 0x7ff8000000000000 := by decide

def branch (p : Bool) (x y : D) := if p then x else y
def extrema (prefer : Bool) (x y : D) :=
  if nan x then y else if nan y || prefer then x else y

theorem extrema_select (prefer : Bool) (x y : D) :
    branch (nan x) y (branch (nan y) x (branch prefer x y)) = extrema prefer x y := by
  cases prefer <;> cases h : nan x <;> cases k : nan y <;> simp [branch,extrema,h,k]

theorem encoded_binary (op : D → D → D) (x y : D) :
    let d := op (join (lo x) (hi x)) (join (lo y) (hi y))
    join (lo d) (hi d) = op x y := by simp [roundtrip]

/-- The high word is the next plane. Every lane must stay within the
    allocated transfer and neither plane may alias the other. -/
theorem two_planes {i j n field width : Nat} (a : i < n) (b : j < n)
    (size : n < 2^32) (valid : field+1 < width) (budget : width ≤ 65536) :
    field*n+i < (field+1)*n+j ∧ (field+1)*n+j < width*n ∧
    4*(width*n) < 2^64 := by
  have bound := Nat.mul_le_mul_right n valid
  have cap := Nat.mul_le_mul_right n budget
  simp only [Nat.succ_mul] at bound ⊢
  omega

def edge (n k workers : Nat) := n*k/workers

theorem split_domain {n k workers : Nat} (size : n < 2^32) (part : k < workers)
    (limit : workers ≤ 256) :
    edge n 0 workers = 0 ∧ edge n workers workers = n ∧
    edge n k workers ≤ edge n (k+1) workers ∧ edge n (k+1) workers ≤ n ∧
    n*(k+1) < 2^64 := by
  have pos : 0 < workers := by omega
  have last : edge n workers workers = n := Nat.mul_div_cancel n pos
  have upper := Nat.mul_le_mul_left n (show k+1 ≤ 256 by omega)
  refine ⟨by simp [edge], last, ?_, ?_, by omega⟩
  · exact Nat.div_le_div_right (Nat.mul_le_mul_left n (Nat.le_succ k))
  · exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left n part)) (Nat.le_of_eq last)

def total (xs : List D) : D := xs.foldr (· + ·) 0

theorem total_append (xs ys : List D) : total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => exact (congrArg (x + ·) ih).trans (BitVec.add_assoc _ _ _).symm

theorem chunks (xs : List (List D)) : total (xs.map total) = total xs.flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change total x + total (xs.map total) = total (x ++ xs.flatten)
    rw [ih, total_append]

theorem order {xs ys : List D} (perm : xs.Perm ys) : total xs = total ys := by
  induction perm with
  | nil => rfl
  | cons x _ h => exact congrArg (x + ·) h
  | swap x y zs =>
    change y + (x + total zs) = x + (y + total zs)
    rw [← BitVec.add_assoc, BitVec.add_comm y x, BitVec.add_assoc]
  | trans _ _ a b => exact a.trans b

theorem partition {xs ys : List (List D)} (perm : xs.flatten.Perm ys.flatten) :
    total (xs.map total) = total (ys.map total) := by
  rw [chunks,chunks,order perm]

theorem zero_padding (xs : List D) (count : Nat) :
    total (xs ++ List.replicate count (0 : D)) = total xs := by
  have aux : total (List.replicate count (0 : D)) = 0 := by
    induction count with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change (0 : D) + total (List.replicate n (0 : D)) = 0
      rw [ih]
      rfl
  rw [total_append,aux]
  exact BitVec.add_zero _

#print axioms split_domain
#print axioms zero_padding
#print axioms plane_pair
#print axioms consumed
#print axioms fixed
#print axioms direct
#print axioms never_narrow
#print axioms bit_width
#print axioms modular
#print axioms division_failure
#print axioms quotient_remainder
#print axioms zero_extend
#print axioms shift
#print axioms roundtrip
#print axioms apart
#print axioms four_bytes
#print axioms eight_bytes
#print axioms saturation
#print axioms canonical
#print axioms special
#print axioms extrema_select
#print axioms encoded_binary
#print axioms two_planes
#print axioms partition
end Sator.KernelWide
