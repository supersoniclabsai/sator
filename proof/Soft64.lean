import Binary64

/-! An executable binary64 reference. Finite magnitudes are integers in
    units of 2^-1074. No operation calls the host floating-point library. -/
namespace Sator.Soft64
open Binary64

def scale : Nat := 2^1074
def hidden : Nat := 2^52
def infinity : Nat := 2047 * hidden

def sign (x : Bits) : Bool := x.msb
def magnitude (x : Bits) : Nat := x.toNat % 2^63
def infinite (x : Bits) : Bool := magnitude x == infinity
def zero (x : Bits) : Bool := magnitude x == 0

def assemble (negative : Bool) (m : Nat) : Bits :=
  BitVec.ofNat 64 ((if negative then 2^63 else 0) + min m infinity)

def units (x : Bits) : Nat :=
  let m := magnitude x
  let e := m / hidden
  if e == 0 then m else (hidden + m % hidden) * 2^(e-1)

def nearest (n d : Nat) : Nat :=
  let q := n/d
  let twice := 2*(n%d)
  if twice > d ∨ (twice = d ∧ q%2 = 1) then q+1 else q

/-- No more than half an interval away. A midpoint selects an even
    significand, including carries into the next exponent. -/
theorem nearest_spec (n d : Nat) (pos : d > 0) :
    let r := nearest n d
    2*(d*r) ≤ 2*n+d ∧ 2*n ≤ 2*(d*r)+d ∧
    (2*(d*r) = 2*n+d ∨ 2*n = 2*(d*r)+d → r%2 = 0) := by
  have := Nat.mod_add_div n d
  have := Nat.mod_lt n pos
  simp only [nearest]
  split
  · rw [Nat.mul_succ]
    omega
  · omega

def shift (floor : Nat) : Nat := floor.log2 - 52

/-- The selected interval has a 53-bit significand before rounding,
    except for subnormals and zero, for which the unit spacing is one. -/
theorem spacing (n d : Nat) :
    let s := shift (n/d)
    (s = 0 ∨ 2^52 ≤ n/(d*2^s)) ∧ n/(d*2^s) < 2^53 := by
  let q := n/d
  have high := Nat.lt_log2_self (n := q)
  simp only [shift, ← Nat.div_div_eq_div_mul]
  constructor
  · by_cases small : q.log2 ≤ 52
    · exact Or.inl (Nat.sub_eq_zero_of_le small)
    right
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr
    rw [← Nat.pow_add, Nat.add_sub_of_le (show 52 ≤ q.log2 by omega)]
    exact Nat.log2_self_le (by intro h; simp [h] at small)
  · apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mpr
    rw [← Nat.pow_add]
    exact Nat.lt_of_lt_of_le high (Nat.pow_le_pow_right (by decide) (by unfold q; omega))

def ratio (negative : Bool) (n d : Nat) : Bits :=
  let s := shift (n/d)
  assemble negative (s * hidden + nearest n (d * 2^s))

theorem exact_step (m step : Nat) (pos : 0 < step) :
    nearest (m * step) step = m := by
  simp [nearest, Nat.mul_div_cancel _ pos, Nat.ne_of_lt pos]

theorem normal (s m : Nat) (lo : 2^52 ≤ m) (hi : m < 2^53) (negative : Bool) :
    ratio negative (m * 2^s) 1 = assemble negative (s * hidden + m) := by
  have pos : 0 < 2^s := Nat.pow_pos (by decide)
  have nz : m*2^s ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) pos)
  have e : (m*2^s).log2 = 52+s := by
    apply (Nat.log2_eq_iff nz).mpr
    rw [show 52+s+1 = 53+s by omega, Nat.pow_add, Nat.pow_add]
    exact ⟨Nat.mul_le_mul_right _ lo, Nat.mul_lt_mul_of_pos_right hi pos⟩
  have h : shift (m*2^s) = s := by simp [shift, e]
  simp only [ratio, Nat.div_one, h, Nat.one_mul, exact_step m _ pos]

theorem denormal (m : Nat) (hi : m < 2^52) (negative : Bool) :
    ratio negative m 1 = assemble negative m := by
  have h : shift m = 0 := by
    by_cases z : m = 0
    · subst m; decide
    exact Nat.sub_eq_zero_of_le (Nat.le_of_lt ((Nat.log2_lt z).mpr hi))
  have n := exact_step m 1 (by decide)
  rw [Nat.mul_one] at n
  simp [ratio,h,n]

/-- Every finite input, including both encodings of zero, is recovered
    exactly from its sign and the integer count of least subnormals. -/
theorem finite_roundtrip (x : Bits) (finite : magnitude x < infinity) :
    ratio (sign x) (units x) 1 = x := by
  have bits : assemble (sign x) (magnitude x) = x := by
    unfold assemble
    rw [Nat.min_eq_left (Nat.le_of_lt finite)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, sign, BitVec.msb_eq_decide, magnitude]
    have := x.isLt
    split <;> simp_all only [decide_eq_true_eq] <;> omega
  simp only [units]
  split
  · rw [denormal, bits]
    rename_i small
    simp only [beq_iff_eq, hidden] at small
    omega
  · rename_i large
    have bound := Nat.mod_lt (magnitude x) (show 0 < hidden by decide)
    rw [normal]
    · have eq : (magnitude x / hidden - 1) * hidden +
          (hidden + magnitude x % hidden) = magnitude x := by
        simp only [beq_iff_eq, hidden] at large bound ⊢
        omega
      rw [eq,bits]
    · exact Nat.le_add_right _ _
    · unfold hidden at *
      omega

def ofWord (n : Nat) := ratio false (n*scale) 1

def toWord (x : Bits) : Nat :=
  if sign x || isNaN x then 0 else min (2^32-1) (units x / scale)

def neg (x : Bits) := x ^^^ 0x8000000000000000
def abs (x : Bits) := x &&& 0x7fffffffffffffff

def equal (x y : Bits) : Bool :=
  !(isNaN x || isNaN y) && (x == y || (zero x && zero y))

def less (x y : Bits) : Bool :=
  if isNaN x || isNaN y || (zero x && zero y) then false
  else if sign x != sign y then sign x
  else if sign x then magnitude y < magnitude x else magnitude x < magnitude y

def minimum (x y : Bits) := if isNaN x || less y x then y else x
def maximum (x y : Bits) := if isNaN x || less x y then y else x

def add (x y : Bits) : Bits :=
  if isNaN x || isNaN y then canonical
  else if infinite x then
    if infinite y && sign x != sign y then canonical else x
  else if infinite y then y
  else if sign x == sign y then ratio (sign x) (units x + units y) 1
  else if units x == units y then 0
  else if units x > units y then ratio (sign x) (units x - units y) 1
  else ratio (sign y) (units y - units x) 1

def sub (x y : Bits) := add x (neg y)

def mul (x y : Bits) : Bits :=
  let s := sign x != sign y
  if isNaN x || isNaN y || (infinite x && zero y) || (zero x && infinite y) then canonical
  else if infinite x || infinite y then assemble s infinity
  else ratio s (units x * units y) scale

def div (x y : Bits) : Bits :=
  let s := sign x != sign y
  if isNaN x || isNaN y || (zero x && zero y) || (infinite x && infinite y) then canonical
  else if infinite x || zero y then assemble s infinity
  else if infinite y then assemble s 0
  else ratio s (units x * scale) (units y)

def rem (x y : Bits) : Bits :=
  if isNaN x || isNaN y || infinite x || zero y then canonical
  else if infinite y then x
  else ratio (sign x) (units x % units y) 1

def rootRound (n step : Nat) : Nat :=
  let q := n.sqrt / step
  let twice := (2*q+1)*step
  if 4*n > twice*twice ∨ (4*n = twice*twice ∧ q%2 = 1) then q+1 else q

theorem root_interval (n step : Nat) (pos : 0 < step) :
    let q := n.sqrt / step
    (q*step)*(q*step) ≤ n ∧ n < ((q+1)*step)*((q+1)*step) := by
  dsimp only
  have low : n.sqrt / step * step ≤ n.sqrt := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le ..
  have high := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (n.sqrt / step))
  exact ⟨Nat.le_trans (Nat.mul_self_le_mul_self low) (Nat.sqrt_le n),
    Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt n) (Nat.mul_self_le_mul_self high)⟩

def sqrt (x : Bits) : Bits :=
  if zero x then x
  else if isNaN x || sign x then canonical
  else if infinite x then x
  else
    let n := units x * scale
    let s := shift n.sqrt
    assemble false (s * hidden + rootRound n (2^s))

/-- Decimal inputs are rounded once, including when the magnitude is
    smaller than the least subnormal. An exponent is allowed for CLI data. -/
def decimal (raw : String) : Option Bits := do
  guard (raw.utf8ByteSize ≤ 1200)
  let negative := raw.startsWith "-"
  let body := if negative || raw.startsWith "+" then (raw.drop 1).toString else raw
  if body.toLower == "nan" then return canonical
  if ["inf","infinity"].contains body.toLower then return assemble negative infinity
  let (base,e) ← match body.toLower.splitOn "e" with
    | [base] => some (base, (0 : Int))
    | [base,exp] => do
      let t := if exp.startsWith "+" then (exp.drop 1).toString else exp
      guard (!(exp.startsWith "+" && t.startsWith "-"))
      let i ← t.toInt?
      guard (i.natAbs ≤ 1600)
      pure (base,i)
    | _ => none
  let (whole,frac) ← match base.splitOn "." with
    | [a] => some (a,"")
    | [a,b] => some (a,b)
    | _ => none
  let n ← (whole ++ frac).toNat?
  let p := e - Int.ofNat frac.length
  return ratio negative (n * scale * 10^p.toNat) (10^(-p).toNat)

end Sator.Soft64

#print axioms Sator.Soft64.nearest_spec
#print axioms Sator.Soft64.spacing
#print axioms Sator.Soft64.root_interval
#print axioms Sator.Soft64.finite_roundtrip
