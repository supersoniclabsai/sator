import Std

/-! Bounds, coverage and byte recurrences for the graph and PNG exporters. -/
namespace Sator.LayoutDataset

theorem graph_capacity {nodes shapes : Nat} (hn : nodes ≤ 4096)
    (hr : shapes ≤ 32768) :
    1024 + nodes * 78 + shapes * 54 ≤ 2 * 1024 * 1024 := by omega

-- JSON rows include the following comma. Nine punctuation bytes for
-- each node, five per edge and eight per rectangle.
theorem row_allowances :
    (1 + 4 + 4 + 7 + 3 + 10 + 10 + 9) + 2 * (4 + 4 + 1 + 5) ≤ 78 ∧
    (1 + 10 + 4 + 7 + 3 + 10 + 10 + 9) + (4 + 4 + 1 + 5) ≤ 78 ∧
    3 + 3 + 4 * 10 + 8 ≤ 54 := by decide

theorem decimal_step (x : Nat) : x / 10 * 10 + x % 10 = x ∧ x % 10 < 10 := by omega

def lower (x span pixels : Nat) := x * pixels / span
def upper (x span pixels : Nat) := (x * pixels + span - 1) / span

theorem project {a b span pixels : Nat} (ab : a < b) (bound : b ≤ span)
    (positive : 0 < pixels) :
    lower a span pixels < upper b span pixels ∧ upper b span pixels ≤ pixels := by
  have hs : 0 < span := by omega
  have strict := Nat.mul_lt_mul_of_pos_right ab positive
  have le := Nat.mul_le_mul_right pixels bound
  have floor := Nat.div_mul_le_self (a * pixels) span
  have ceil := Nat.mod_lt (b * pixels + span - 1) hs
  have total := Nat.div_add_mod (b * pixels + span - 1) span
  rw [Nat.mul_comm span] at total
  unfold lower upper
  constructor
  · apply Nat.lt_of_not_ge
    intro h
    have inv := Nat.mul_le_mul_right span h
    omega
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hs, Nat.succ_mul, Nat.mul_comm pixels]
    omega

theorem project_fits {x span pixels : Nat} (hx : x ≤ span)
    (hs : span ≤ 2147483647) (hp : pixels ≤ 992) :
    x * pixels + span < 2^64 := by
  have := Nat.mul_le_mul_left x hp
  omega

-- A signed pair of endpoints becomes one half-open interval under a sum.
def delta (a b i : Nat) : Int :=
  (if a = i then 1 else 0) - (if b = i then 1 else 0)

def integrate (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | i + 1 => integrate f i + f (i + 1)

theorem interval {a b : Nat} (ab : a < b) (i : Nat) :
    integrate (delta a b) i = if a ≤ i ∧ i < b then 1 else 0 := by
  induction i with
  | zero => simp only [integrate, delta]; grind
  | succ i ih =>
    rw [integrate, ih]
    unfold delta
    grind

theorem factor (f : Nat → Int) (k : Int) (i : Nat) :
    integrate (fun j => f j * k) i = integrate f i * k := by
  induction i with
  | zero => rfl
  | succ i ih => rw [integrate, integrate, ih, Int.add_mul]

theorem rectangle {l r b t : Nat} (lr : l < r) (bt : b < t) (x y : Nat) :
    integrate (fun j => integrate (fun i => delta l r i * delta b t j) x) y =
      if l ≤ x ∧ x < r ∧ b ≤ y ∧ y < t then 1 else 0 := by
  simp only [factor, interval lr]
  have commute (f : Nat → Int) (k : Int) :
      integrate (fun j => k * f j) y = integrate f y * k := by
    simp only [Int.mul_comm k (f _)]
    exact factor f k y
  rw [commute, interval bt]
  grind

theorem mask_channels (red green blue : Bool) :
    let pixel := (if red then 65536 else 0) + (if green then 256 else 0) +
      (if blue then 1 else 0)
    pixel / 65536 = (if red then 1 else 0) ∧
    pixel / 256 % 256 = (if green then 1 else 0) ∧
    pixel % 256 = (if blue then 1 else 0) := by
  cases red <;> cases green <;> cases blue <;> decide

def row := 1 + 3 * 1024
def block := 16 * row
def stream := 2 + 36 * (5 + block) + 4
def image := 8 + (12 + 13) + (12 + stream) + 12

theorem stored_block :
    36 * 16 = 576 ∧ block < 65536 ∧ 65535 - block + block = 65535 ∧
    stream = 1770234 ∧ image = 1770291 ∧ image < 2 * 1024 * 1024 := by decide

theorem scanline_offset {y x chan : Nat}
    (hy : y < 576) (hx : x < 1024) (hc : chan < 3) :
    y / 16 < 36 ∧ y % 16 * row + 1 + 3 * x + chan < block ∧
    (y / 16) * (5 + block) + 2 + 5 + y % 16 * row + 1 + 3 * x + chan < stream - 4 := by
  unfold stream block row
  omega

theorem adler_step {a b byte : Nat} (ha : a < 65521) (hb : b < 65521) (h : byte < 256) :
    let first := (a + byte) % 65521
    let next := (b + first) % 65521
    a + byte ≤ 65775 ∧ b + first ≤ 131040 ∧
    first < 65521 ∧ next < 65521 ∧ first + 65536 * next < 2^32 := by
  simp only
  omega

-- CRC-32/ISO-HDLC, reflected polynomial. Processing a byte via a table
-- has exactly the same state transition as eight bit-level updates.
def tick (x : Nat) := (x / 2) ^^^ (if x % 2 = 1 then 0xedb88320 else 0)
def ticks : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => ticks n (tick x)

theorem shifted (x z n : Nat) :
    ticks n (x ^^^ (2^n * z)) = ticks n x ^^^ z := by
  induction n generalizing x with
  | zero => simp [ticks]
  | succ n ih =>
    have even : (2^(n+1) * z) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
      omega
    have half : (2^(n+1) * z) / 2 = 2^n * z := by
      rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
      omega
    have single : tick (x ^^^ (2^(n+1) * z)) = tick x ^^^ (2^n * z) := by
      simp only [tick, Nat.xor_div_two, half, Nat.xor_mod_two_eq_one, even]
      by_cases hx : x % 2 = 1 <;> simp [hx] <;> ac_rfl
    rw [ticks, single, ih, ticks]

theorem partition (x n : Nat) :
    x % 2^n ^^^ (2^n * (x / 2^n)) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · simp [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_mul, hj, Nat.not_le_of_gt hj]
  · have h := Nat.le_of_not_gt hj
    simp [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_mul, hj, h, Nat.testBit_div_two_pow]

theorem table_step (crc byte : Nat) (hb : byte < 256) :
    ticks 8 (crc ^^^ byte) = ticks 8 ((crc ^^^ byte) % 256) ^^^ (crc / 256) := by
  have high : (crc ^^^ byte) / 2^8 = crc / 256 := by
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt hb, Nat.xor_zero]
  have split := partition (crc ^^^ byte) 8
  rw [high] at split
  conv => lhs; rw [← split]
  exact shifted _ _ 8

end Sator.LayoutDataset
