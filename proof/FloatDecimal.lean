import FloatSource

/-! Arithmetic at the final rounding step of OPERA's fp_decimal.
    The independent reader starts from the exact decimal fraction.
    The implementation extracts bits by division and doubling. The
    equivalence below assumes extraction gave the stated guard and tail. -/
namespace Sator.FloatSource.Decimal
open Soft64 Binary64

/-- Low-word increment with carry to the high word, followed by the
    same overflow check as fp_decimal. -/
def finish (m : Nat) (increment : Bool) : Option Nat :=
  let lo := m % 2^32
  let hi := m / 2^32
  let low := if increment then (lo + 1) % 2^32 else lo
  let high := if increment && low == 0 then hi + 1 else hi
  if high ≥ 0x7ff00000 then none else some (high * 2^32 + low)

theorem carry (m : Nat) (inc : Bool) :
    finish m inc = if m + inc.toNat ≥ infinity then none else some (m + inc.toNat) := by
  have finish_eq (hi lo : Nat) (h : lo < 2^32) :
      (if hi ≥ 0x7ff00000 then none else some (hi * 2^32 + lo)) =
      (if hi * 2^32 + lo ≥ infinity then none else some (hi * 2^32 + lo)) := by
    unfold infinity hidden
    split <;> split <;> first | rfl | omega
  have join : m / 2^32 * 2^32 + m % 2^32 = m := by
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have bound : m % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
  cases inc
  · simp only [finish,Bool.toNat_false,Bool.false_and,Bool.false_eq_true,ite_false,
      Nat.add_zero]
    rw [finish_eq _ _ bound,join]
  simp only [finish,Bool.toNat_true,Bool.true_and,ite_true,beq_iff_eq]
  by_cases last : m % 2^32 + 1 = 2^32
  · have plus : (m / 2^32 + 1) * 2^32 + 0 = m + 1 := by
      calc
        _ = m / 2^32 * 2^32 + (m % 2^32 + 1) := by
          rw [last,Nat.add_zero,Nat.add_mul,Nat.one_mul]
        _ = _ := by rw [← Nat.add_assoc,join]
    rw [last,Nat.mod_self,ite_eq_left rfl,finish_eq _ _ (by decide),plus]
  have small : m % 2^32 + 1 < 2^32 := by omega
  rw [Nat.mod_eq_of_lt small,ite_eq_right (Nat.succ_ne_zero _),finish_eq _ _ small,
      ← Nat.add_assoc,join]

/-- Test the guard bit, the remaining tail and the low bit retained.
    r/d is the exact remainder in units of the rounding interval. -/
def bump (r d m : Nat) : Bool :=
  decide (2*r ≥ d) && (decide (2*r > d) || m % 2 == 1)

theorem rounding (n d s : Nat) :
    let m := s * hidden + n / d
    m + (bump (n%d) d m).toNat = s * hidden + nearest n d := by
  have even : (s * hidden + n/d) % 2 = n/d % 2 := by
    rw [Nat.add_mod,Nat.mul_mod,show hidden % 2 = 0 by decide,Nat.mul_zero,
        Nat.zero_add,Nat.mod_mod]
  have flag : bump (n%d) d (s*hidden + n/d) = true ↔
      2*(n%d) > d ∨ (2*(n%d) = d ∧ n/d%2 = 1) := by
    simp only [bump,even,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
    omega
  simp only [nearest,← flag]
  cases bump (n%d) d (s*hidden + n/d) <;> simp [Nat.add_assoc]

def checked (m : Nat) : Option Nat :=
  finiteLiteral (assemble false m)

theorem checked_eq (m : Nat) :
    checked m = if m ≥ infinity then none else some m := by
  have bound : min m infinity ≤ infinity := Nat.min_le_right _ _
  have h₆₃ : min m infinity < 2^63 := Nat.lt_of_le_of_lt bound (by decide)
  have h₆₄ : min m infinity < 2^64 := Nat.lt_of_le_of_lt bound (by decide)
  simp only [checked,finiteLiteral,infinite,magnitude,assemble,BitVec.toNat_ofNat,Bool.false_eq_true,
    ite_false,Nat.zero_add,beq_iff_eq,Nat.mod_eq_of_lt h₆₃,Nat.mod_eq_of_lt h₆₄]
  by_cases large : m ≥ infinity
  · rw [Nat.min_eq_right large,ite_eq_left rfl,ite_eq_left large]
  have small := Nat.lt_of_not_ge large
  rw [Nat.min_eq_left (Nat.le_of_lt small),ite_eq_right (Nat.ne_of_lt small),ite_eq_right large]

def convert (n d : Nat) : Option Nat :=
  let s := shift (n / d)
  let step := d * 2^s
  let m := s * hidden + n / step
  finish m (bump (n % step) step m)

theorem convert_eq (n d : Nat) :
    convert n d = checked (shift (n/d) * hidden + nearest n (d*2^shift (n/d))) := by
  unfold convert
  dsimp only
  have eq := rounding n (d*2^shift (n/d)) (shift (n/d))
  dsimp only at eq
  rw [carry,eq,checked_eq]

theorem unsigned (n d : Nat) :
    unsignedLiteral n d = (convert n d).map (.lit 64) := by
  rw [convert_eq]
  rfl

/-- Exactly the emitted unsigned literal, or rejection on overflow.
    This includes carries into the next exponent and the subnormal range. -/
theorem literal (token : String) (direct : Bool) (n places : Nat)
    (parsed : decimalParts token direct = some (n,places)) :
    decimalLiteral token direct =
      (convert (n * scale) (10^places)).map (.lit 64) := by
  rw [decimalLiteral,parsed,Option.bind_some]
  exact unsigned (n * scale) (10^places)

#print axioms literal
end Sator.FloatSource.Decimal
