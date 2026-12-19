import Binary64

/-! Two U32 limbs and one U64 register implement the same modular steps.
    Repeating those steps preserves the complete bit pattern. -/
namespace Sator.GpuWordWidth
open Binary64

abbrev Pair := Word × Word
def value (x : Pair) := deviceJoin x.1 x.2

theorem read_back (x : Bits) : value (devicePair x) = x := register x

theorem unpack (x : Pair) : devicePair (value x) = x := words x.1 x.2

def add (x y : Pair) : Pair :=
  let s := x.1 + y.1
  let carry : Word := if s < x.1 then 1 else 0
  (s, x.2 + y.2 + carry)

theorem add_step (x y : Pair) : value (add x y) = value x + value y := by
  apply BitVec.eq_of_toNat_eq
  have a := x.1.isLt
  have b := y.1.isLt
  simp only [value, add, deviceJoin, BitVec.toNat_append_eq_mul_add,
    BitVec.toNat_add, BitVec.lt_def]
  have one : (1 : Word).toNat = 1 := rfl
  have zero : (0 : Word).toNat = 0 := rfl
  split <;> omega

/-- The carry-out bit of a 32-bit sum is the comparison of the wrapped
    low word with the old low word. This is also the PTX add.cc flag. -/
theorem carry (a b : Word) : (a + b < a) ↔ 2^32 ≤ a.toNat + b.toNat := by
  rw [BitVec.lt_def, BitVec.toNat_add]
  have x := a.isLt
  have y := b.isLt
  omega

def addCC (x y : Pair) : Pair :=
  let flag : Word := if 2^32 ≤ x.1.toNat + y.1.toNat then 1 else 0
  (x.1 + y.1, x.2 + y.2 + flag)

theorem addCC_step (x y : Pair) : value (addCC x y) = value x + value y := by
  rw [← add_step]
  simp only [addCC, add, carry]

def left9 (x : Pair) : Pair :=
  (x.1 <<< 9, (x.2 <<< 9) ||| (x.1 >>> 23))

theorem left9_step (x : Pair) : value (left9 x) = value x <<< 9 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i h
  simp only [value, left9, deviceJoin, BitVec.getLsbD_append,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
  by_cases low : i < 32
  · simp [low, h, show i-9 < 32 by omega]
  by_cases cross : i < 41
  · simp [low, h, show i-9 < 32 by omega, show i-32 < 9 by omega,
      show ¬i < 9 by omega, show 23+(i-32) = i-9 by omega]
  have gone : x.1.getLsbD (23+(i-32)) = false := by
    simp [BitVec.getLsbD_eq_decide_getElem, show ¬23+(i-32) < 32 by omega]
  simp [low, h, show ¬i-9 < 32 by omega, show ¬i-32 < 9 by omega,
    show ¬i < 9 by omega, show i-32 < 32 by omega, gone, show i-32-9 = i-9-32 by omega]

def xor (x y : Pair) : Pair := (x.1 ^^^ y.1, x.2 ^^^ y.2)

theorem xor_step (x y : Pair) : value (xor x y) = value x ^^^ value y :=
  BitVec.xor_append.symm

def mix (x : Pair) : Pair := xor (left9 x) x

theorem mix_step (x : Pair) : value (mix x) = (value x <<< 9) ^^^ value x := by
  rw [mix, xor_step, left9_step]

def repeatStep {α : Type} (f : α → α) (x : α) : Nat → α
  | 0 => x
  | n+1 => f (repeatStep f x n)

theorem chain (f : Pair → Pair) (g : Bits → Bits)
    (step : ∀ p, value (f p) = g (value p)) (x : Bits) (n : Nat) :
    value (repeatStep f (devicePair x) n) = repeatStep g x n := by
  induction n with
  | zero => exact read_back x
  | succ n ih => rw [repeatStep, step, ih, repeatStep]

theorem add_chain (x y : Bits) (n : Nat) :
    value (repeatStep (fun p => add p (devicePair y)) (devicePair x) n) =
      repeatStep (· + y) x n :=
  chain _ _ (fun p => by rw [add_step, read_back]) x n

theorem addCC_chain (x y : Bits) (n : Nat) :
    value (repeatStep (fun p => addCC p (devicePair y)) (devicePair x) n) =
      repeatStep (· + y) x n :=
  chain _ _ (fun p => by rw [addCC_step, read_back]) x n

theorem mix_chain (x : Bits) (n : Nat) :
    value (repeatStep mix (devicePair x) n) = repeatStep (fun z : Bits => (z <<< 9) ^^^ z) x n :=
  chain _ _ mix_step x n

def mulhi (a b : Word) := BitVec.ofNat 32 (a.toNat * b.toNat / 2^32)

def multiply (x y : Pair) : Pair :=
  (x.1 * y.1, mulhi x.1 y.1 + x.2 * y.1 + x.1 * y.2)

theorem mul_step (x y : Pair) : value (multiply x y) = value x * value y := by
  apply BitVec.eq_of_toNat_eq
  let B := 2^32
  have expand (a b c d : Nat) :
      (b*B + a)*(d*B+c) = b*d*(B*B) + a*d*B + (b*c*B + a*c) := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
    ac_rfl
  simp only [value, multiply, deviceJoin, BitVec.toNat_append_eq_mul_add,
    BitVec.toNat_mul, BitVec.toNat_add, mulhi, BitVec.toNat_ofNat]
  rw [expand]
  unfold B
  omega

theorem mul_chain (x y : Bits) (n : Nat) :
    value (repeatStep (fun p => multiply p (devicePair y)) (devicePair x) n) =
      repeatStep (· * y) x n :=
  chain _ _ (fun p => by rw [mul_step, read_back]) x n

/-- Wide loads, 32-bit neighbors and two planes carry the same payload. -/
def packedWords (x : Nat → Bits) (k : Nat) :=
  let p := devicePair (x (k/2))
  if k%2 = 0 then p.1 else p.2

def planarWords (x : Nat → Bits) (n k : Nat) :=
  if k < n then (devicePair (x k)).1 else (devicePair (x (k-n))).2

theorem memory (x : Nat → Bits) (i n : Nat) (lane : i < n) :
    deviceJoin (packedWords x (2*i)) (packedWords x (2*i+1)) = x i ∧
    deviceJoin (planarWords x n i) (planarWords x n (n+i)) = x i ∧
    2*i+1 < 2*n ∧ n+i < 2*n := by
  have a : 2*i / 2 = i := by omega
  have b : (2*i+1)/2 = i := by omega
  have c : 2*i % 2 = 0 := by omega
  have d : (2*i+1)%2 ≠ 0 := by omega
  have e : ¬n+i < n := by omega
  refine ⟨?_, ?_, by omega, by omega⟩
  · simp only [packedWords, a, b, c, d, ↓reduceIte]
    exact register _
  · simp only [planarWords, lane, e, ↓reduceIte, Nat.add_sub_cancel_left]
    exact register _

theorem alignment (base i n offset : Nat) (aligned : base % 256 = 0)
    (extent : n % 64 = 0) (displacement : offset = 0 ∨ offset = 8) :
    (base + offset + 8*i) % 8 = 0 ∧ (base + offset + 4*i) % 4 = 0 ∧
    (base + offset + 4*n) % 32 = offset := by omega

#print axioms memory
#print axioms alignment
#print axioms read_back
#print axioms unpack
#print axioms carry
#print axioms addCC_step
#print axioms addCC_chain
#print axioms add_step
#print axioms left9_step
#print axioms xor_step
#print axioms mix_step
#print axioms add_chain
#print axioms mix_chain
#print axioms mul_step
#print axioms mul_chain
end Sator.GpuWordWidth
