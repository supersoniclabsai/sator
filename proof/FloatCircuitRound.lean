import Soft64

/-! Arithmetic of the right-shift and round stages of fpu64.v. The
    significand includes three low bits: guard, round and sticky. -/
namespace Sator.FloatSource.Circuit.Round

def jam (m : Nat) : Nat := 2 * (m / 4) + if m % 4 = 0 then 0 else 1

def shift (m : Nat) : Nat → Nat
  | 0 => m
  | k+1 => jam (shift m k)

def pack (m : Nat) : Nat :=
  let keep := m / 8
  let guardBit := m / 4 % 2
  let roundBit := m / 2 % 2
  let sticky := m % 2
  keep + if guardBit = 1 ∧ (keep % 2 = 1 ∨ roundBit = 1 ∨ sticky = 1) then 1 else 0

theorem retained (m k : Nat) :
    shift m k / 2 = m / (2^(k+1)) ∧
    (shift m k % 2 = 0 ↔ m % (2^(k+1)) = 0) := by
  induction k with
  | zero => simp [shift]
  | succ k ih =>
    have pos := Nat.pow_pos (n := k+1) (by decide : 0 < 2)
    rw [shift, jam, Nat.pow_succ 2 (k+1), ← Nat.div_div_eq_div_mul, Nat.mod_mul]
    simp only [Nat.add_eq_zero_iff, Nat.mul_eq_zero, Nat.ne_of_gt pos, false_or]
    split <;> omega

private theorem scale (m d v : Nat) (pos : 0 < d)
    (top : v / 2 = m / d) (low : v % 2 = 0 ↔ m % d = 0) :
    pack v = Soft64.nearest m (d * 4) := by
  have rem := Nat.mod_lt m pos
  have cases : m / d % 4 = 0 ∨ m / d % 4 = 1 ∨ m / d % 4 = 2 ∨ m / d % 4 = 3 := by omega
  unfold pack Soft64.nearest
  rw [← Nat.div_div_eq_div_mul, Nat.mod_mul]
  rcases cases with h|h|h|h <;> rw [h] <;> simp only <;> split <;> split <;> omega

/-- Jam for any number of cycles followed by the round stage implements
    one nearest-even rounding at the final scale. This includes ties and
    carries out of the 53-bit retained field. -/
theorem correct (m k : Nat) :
    pack (shift m k) = Soft64.nearest m (2^k * 8) := by
  have h := retained m k
  rw [show 2^k * 8 = 2^(k+1) * 4 by rw [Nat.pow_succ]; omega]
  exact scale m _ _ (Nat.pow_pos (by decide)) h.1 h.2

-- Mirror {1'b0,v[56:2],|v[1:0]} and the 54-bit rounded wire.
def jamReg (v : BitVec 57) : BitVec 57 :=
  (0#1 ++ v.extractLsb' 2 55) ++
    (if v.extractLsb' 0 2 = 0#2 then 0#1 else 1#1)

def shiftReg (v : BitVec 57) : Nat → BitVec 57
  | 0 => v
  | k+1 => jamReg (shiftReg v k)

def rounded (a : BitVec 57) : BitVec 54 :=
  (0#1 ++ a.extractLsb' 3 53) +
    if a.extractLsb' 2 1 = 1#1 ∧ (a.extractLsb' 3 1 = 1#1 ∨ a.extractLsb' 0 2 ≠ 0#2)
    then 1#54 else 0#54

theorem jamReg_value (v : BitVec 57) : (jamReg v).toNat = jam v.toNat := by
  have bound := v.isLt
  simp only [jamReg, jam, BitVec.toNat_append_eq_mul_add, ← BitVec.toNat_inj,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  simp only [Nat.reducePow, Nat.div_one]
  split <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem shiftReg_value (v : BitVec 57) (k : Nat) :
    (shiftReg v k).toNat = shift v.toNat k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [shiftReg, jamReg_value, ih, shift]

theorem rounded_value (a : BitVec 57) (normalized : a.toNat < 2^56) :
    (rounded a).toNat = pack a.toNat := by
  simp only [rounded, pack, BitVec.toNat_add, BitVec.toNat_append_eq_mul_add, ne_eq,
    ← BitVec.toNat_inj, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  split <;> split <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem registers (v : BitVec 57) (k : Nat) (normalized : (shiftReg v k).toNat < 2^56) :
    (rounded (shiftReg v k)).toNat = Soft64.nearest v.toNat (2^k * 8) := by
  rw [rounded_value _ normalized, shiftReg_value, correct]

#print axioms registers
#print axioms correct
end Sator.FloatSource.Circuit.Round
