import FloatDecimal

/-! Fixed-point view of the decimal converter. Generate bits by doubling
    the fractional remainder, then remove low bits by halving. A lost
    guard bit is sticky for every following step. -/
namespace Sator.FloatSource.Decimal
open Soft64

/-- Integer prefix and unconsumed decimal fraction, with divisor d. -/
def digits (n d : Nat) : Nat → Nat × Nat
  | 0 => (n/d,n%d)
  | k+1 =>
    let (q,r) := digits n d k
    (2*q + 2*r/d, 2*r%d)

theorem digits_eq (n d : Nat) (pos : 0 < d) (k : Nat) :
    digits n d k = (n*2^k/d,n*2^k%d) := by
  induction k with
  | zero => simp [digits]
  | succ k ih =>
    have step (m : Nat) : m*2 = d*(2*(m/d)) + 2*(m%d) := by
      rw [Nat.mul_left_comm d 2,← Nat.mul_add,Nat.div_add_mod,Nat.mul_comm]
    rw [digits,ih,Nat.pow_succ,← Nat.mul_assoc,step (n*2^k),
        Nat.mul_add_div pos,Nat.mul_add_mod]

structure Window where
  kept : Nat
  guardBit : Bool
  sticky : Bool

def window (q r d : Nat) : Window :=
  ⟨q, 2*r/d == 1, 2*r%d != 0⟩

def view (n d : Nat) : Window :=
  let r := n % d
  ⟨n/d, decide (2*r ≥ d), decide (r ≠ 0 ∧ 2*r ≠ d)⟩

theorem window_eq (n d : Nat) (pos : 0 < d) :
    window (n/d) (n%d) d = view n d := by
  have bound := Nat.mod_lt n pos
  by_cases low : 2*(n%d) < d
  · simp only [window,view,Nat.div_eq_of_lt low,Nat.mod_eq_of_lt low]
    congr 1 <;> apply Bool.eq_iff_iff.mpr <;>
      simp only [beq_iff_eq,bne_iff_ne,decide_eq_true_eq] <;> omega
  have hi : 2*(n%d)/d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [window,hi,Nat.mod_eq_sub_mod (Nat.le_of_not_gt low),
    Nat.mod_eq_of_lt (show 2*(n%d)-d < d by omega),view]
  congr 1 <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [beq_iff_eq,bne_iff_ne,decide_eq_true_eq,true_iff] <;> omega

def halve (w : Window) : Window :=
  ⟨w.kept/2, w.kept%2 == 1, w.guardBit || w.sticky⟩

theorem halve_eq (n d : Nat) (pos : 0 < d) :
    halve (view n d) = view n (d*2) := by
  have bound := Nat.mod_lt n pos
  simp only [halve,view,Nat.div_div_eq_div_mul,Nat.mod_mul (a := d) (b := 2)]
  rcases Nat.mod_two_eq_zero_or_one (n/d) with h | h <;>
    simp only [h,Nat.mul_zero,Nat.mul_one] <;>
    congr 1 <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq,true_iff] <;> omega

def trim (w : Window) : Nat → Window
  | 0 => w
  | k+1 => halve (trim w k)

theorem trim_eq (n d : Nat) (pos : 0 < d) (k : Nat) :
    trim (view n d) k = view n (d*2^k) := by
  induction k with
  | zero => simp [trim]
  | succ k ih =>
    rw [trim,ih,halve_eq _ _ (Nat.mul_pos pos (Nat.pow_pos (by decide))),
        Nat.pow_succ,Nat.mul_assoc]

def publish (s : Nat) (w : Window) : Option Nat :=
  let m := s*hidden + w.kept
  finish m (w.guardBit && (w.sticky || m%2 == 1))

theorem publish_eq (n d s : Nat) :
    publish s (view n d) = finish (s*hidden + n/d) (bump (n%d) d (s*hidden + n/d)) := by
  simp only [publish,view,bump]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  omega

def extract (n d k : Nat) : Option Nat :=
  let (q,r) := digits n d k
  let s := shift q
  publish s (trim (window q r d) s)

theorem extract_eq (n d k : Nat) (pos : 0 < d) :
    extract n d k = convert (n * 2^k) d := by
  simp only [extract,digits_eq n d pos,window_eq _ d pos,trim_eq _ d pos]
  rw [publish_eq]
  rfl

theorem literal_digits (token : String) (direct : Bool) (n places : Nat)
    (parsed : decimalParts token direct = some (n,places)) :
    decimalLiteral token direct = (extract n (10^places) 1074).map (.lit 64) := by
  rw [literal token direct n places parsed,scale,extract_eq _ _ _ (Nat.pow_pos (by decide))]

#print axioms literal_digits
end Sator.FloatSource.Decimal
