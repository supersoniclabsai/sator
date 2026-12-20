import Std

/-! Two-state semantics for the scalar RTL bit lowering. -/
namespace Sator.LayoutLogic

def bit (b : Bool) : Nat := if b then 1 else 0

inductive Op where
  | band | bor | bxor

def logic : Op → Bool → Bool → Bool
  | .band, x, y => x && y
  | .bor, x, y => x || y
  | .bxor, x, y => x != y

theorem canonical_order (op : Op) (x y : Bool) :
    logic op x y = logic op y x := by
  cases op <;> cases x <;> cases y <;> rfl

theorem constants (x : Bool) :
    (logic .band false x = false) ∧ (logic .band true x = x) ∧
    (logic .bor false x = x) ∧ (logic .bor true x = true) ∧
    (logic .bxor false x = x) ∧ (logic .bxor true x = !x) := by
  cases x <;> decide

theorem repeated (x : Bool) :
    logic .band x x = x ∧ logic .bor x x = x ∧ logic .bxor x x = false ∧
    logic .band x (!x) = false ∧ logic .bor x (!x) = true ∧
    logic .bxor x (!x) = true ∧ (!(!x)) = x := by
  cases x <;> decide

theorem mux (c t f : Bool) :
    logic .bor (logic .band c t) (logic .band (!c) f) = if c then t else f := by
  cases c <;> cases t <;> cases f <;> rfl

def low (x y c : Bool) := logic .bxor (logic .bxor x y) c
def high (x y c : Bool) :=
  logic .bor (logic .band x y) (logic .band (logic .bxor x y) c)

theorem full_adder (x y c : Bool) :
    bit (low x y c) + 2 * bit (high x y c) = bit x + bit y + bit c := by
  cases x <;> cases y <;> cases c <;> rfl

abbrev Bits := Nat → Bool

def value (x : Bits) : Nat → Nat
  | 0 => 0
  | n + 1 => value x n + 2 ^ n * bit (x n)

theorem bounded (x : Bits) (n : Nat) : value x n < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [value, Nat.pow_succ]
    cases h : x n <;> simp [bit] <;> omega

def carry (x y : Bits) (c : Bool) : Nat → Bool
  | 0 => c
  | n + 1 => high (x n) (y n) (carry x y c n)

def add (x y : Bits) (c : Bool) : Bits :=
  fun i => low (x i) (y i) (carry x y c i)

theorem ripple (x y : Bits) (c : Bool) (n : Nat) :
    value (add x y c) n + 2 ^ n * bit (carry x y c n)
      = value x n + value y n + bit c := by
  induction n with
  | zero => simp [value, carry]
  | succ n ih =>
    have step := congrArg (fun k => 2 ^ n * k) (full_adder (x n) (y n) (carry x y c n))
    simp only [Nat.left_distrib, ← Nat.mul_assoc] at step
    simp only [value, add, carry, Nat.pow_succ] at ih ⊢
    omega

theorem low_bits {s h m total : Nat} (valid : s < m) (eq : s + m * h = total) :
    s = total % m := by
  rw [← eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt valid]

theorem addition (x y : Bits) (n : Nat) :
    value (add x y false) n = (value x n + value y n) % 2 ^ n := by
  apply low_bits (bounded _ _) (h := bit (carry x y false n))
  simpa [bit] using ripple x y false n

def inv (x : Bits) : Bits := fun i => !(x i)

theorem complement (x : Bits) (n : Nat) : value x n + value (inv x) n + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [value, value, Nat.pow_succ]
    simp only [inv] at ih ⊢
    cases h : x n <;> simp [bit] <;> omega

theorem subtract_and_compare (x y : Bits) (n : Nat) :
    value (add x (inv y) true) n = (value x n + 2^n - value y n) % 2^n ∧
    (carry x (inv y) true n = true ↔ value y n ≤ value x n) := by
  have h := ripple x (inv y) true n
  have hy := complement y n
  have hs := bounded (add x (inv y) true) n
  have hx := bounded x n
  constructor
  · apply low_bits hs (h := bit (carry x (inv y) true n))
    simp only [bit, ↓reduceIte] at h ⊢
    omega
  · cases e : carry x (inv y) true n <;> simp [e, bit] at h ⊢ <;> omega

def differences (x y : Bits) : Nat → Bool
  | 0 => false
  | n + 1 => logic .bor (differences x y n) (logic .bxor (x n) (y n))

theorem equality (x y : Bits) (n : Nat) :
    differences x y n = false ↔ value x n = value y n := by
  induction n with
  | zero => simp [differences, value]
  | succ n ih =>
    have a := bounded x n
    have b := bounded y n
    rw [differences, value, value]
    cases hx : x n <;> cases hy : y n <;> simp [logic, bit, ih] <;> omega

theorem truncate (x : Bits) (n k : Nat) :
    value x (n + k) % 2^n = value x n := by
  induction k with
  | zero => exact Nat.mod_eq_of_lt (bounded _ _)
  | succ k ih =>
    rw [Nat.add_succ, value, Nat.pow_add, Nat.mul_assoc, Nat.add_mul_mod_self_left, ih]

def shifted (x : Bits) (k : Nat) : Bits :=
  fun i => if k ≤ i then x (i-k) else false

theorem shifted_value (x : Bits) (k n : Nat) :
    value (shifted x k) (k+n) = 2^k * value x n := by
  induction n with
  | zero =>
    suffices h : ∀ i, i ≤ k → value (shifted x k) i = 0 by
      simpa [value] using h k (by omega)
    intro i le
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [value, ih (by omega)]
      simp [shifted, show ¬ k ≤ i by omega, bit]
  | succ n ih =>
    rw [Nat.add_succ, value, ih, value, Nat.left_distrib, Nat.pow_add, Nat.mul_assoc]
    simp [shifted]

theorem gated (x : Bits) (enable : Bool) (n : Nat) :
    value (fun i => logic .band (x i) enable) n = value x n * bit enable := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value, ih, value]
    cases enable <;> simp [logic, bit]

def partialRow (x : Bits) (enable : Bool) (k : Nat) : Bits :=
  fun i => logic .band (shifted x k i) enable

def product (x y : Bits) (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (product x y n k + value (partialRow x (y k) k) n) % 2^n

theorem multiply (x y : Bits) (n k : Nat) :
    product x y n k = value x n * value y k % 2^n := by
  induction k with
  | zero => simp [value, product]
  | succ k ih =>
    have row := truncate (partialRow x (y k) k) n k
    rw [Nat.add_comm n k] at row
    unfold partialRow at row
    rw [gated, shifted_value] at row
    rw [product, ih]
    unfold partialRow
    rw [← row, ← Nat.add_mod,
        value, Nat.left_distrib, Nat.mul_comm (2^k) (value x n), Nat.mul_assoc]

-- Retain a live cone and relocate its edges. The compact IDs can change,
-- but every live sink must still refer to an equivalent gate.
inductive Node where
  | literal (b : Bool)
  | pin (i : Nat)
  | neg (i : Nat)
  | binary (op : Op) (i j : Nat)

def Node.inputs : Node → List Nat
  | .literal _ | .pin _ => []
  | .neg i => [i]
  | .binary _ i j => [i, j]

def Node.rename (f : Nat → Nat) : Node → Node
  | .literal b => .literal b
  | .pin i => .pin i
  | .neg i => .neg (f i)
  | .binary op i j => .binary op (f i) (f j)

def Node.eval (pins v : Bits) : Node → Bool
  | .literal b => b
  | .pin i => pins i
  | .neg i => !(v i)
  | .binary op i j => logic op (v i) (v j)

theorem compact (old new : Nat → Node) (pins v w : Bits) (live : Nat → Prop)
    (f : Nat → Nat) (source : ∀ i, v i = (old i).eval pins v)
    (target : ∀ i, live i → w (f i) = (new (f i)).eval pins w)
    (mapped : ∀ i, live i → new (f i) = (old i).rename f)
    (edges : ∀ i, live i → ∀ j ∈ (old i).inputs, j < i ∧ live j)
    (i : Nat) (h : live i) : w (f i) = v i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have recurse (j : Nat) (used : j ∈ (old i).inputs) : w (f j) = v j := by
      obtain ⟨lt, hj⟩ := edges i h j used
      exact ih j lt hj
    rw [target i h, mapped i h, source i]
    cases node : old i with
    | literal b => rfl
    | pin j => rfl
    | neg j =>
      have step := recurse j (by simp [node, Node.inputs])
      simp [Node.rename, Node.eval, step]
    | binary op j k =>
      have a := recurse j (by simp [node, Node.inputs])
      have b := recurse k (by simp [node, Node.inputs])
      simp [Node.rename, Node.eval, a, b]

-- Entry i is evaluated once in a topological traversal. The source and
-- scratch maps are total functions, with correctness required on the prefix.
def scan (g : Nat → Node) (pins initial : Bits) : Nat → Bits
  | 0 => initial
  | k + 1 =>
    let previous := scan g pins initial k
    fun j => if j = k then (g k).eval pins previous else previous j

theorem reads (node : Node) (pins a b : Bits)
    (eq : ∀ j ∈ node.inputs, a j = b j) :
    node.eval pins a = node.eval pins b := by
  cases node with
  | literal _ | pin _ => rfl
  | neg i => simp [Node.eval, eq i (by simp [Node.inputs])]
  | binary _ i j =>
    simp [Node.eval, eq i (by simp [Node.inputs]), eq j (by simp [Node.inputs])]

theorem forward (g : Nat → Node) (pins initial reference : Bits) (n : Nat)
    (earlier : ∀ i < n, ∀ j ∈ (g i).inputs, j < i)
    (model : ∀ i < n, reference i = (g i).eval pins reference) :
    ∀ i < n, scan g pins initial n i = reference i := by
  induction n with
  | zero => intro i lt; omega
  | succ n ih =>
    have prior := ih (fun i h => earlier i (by omega)) (fun i h => model i (by omega))
    intro i lt
    rw [scan]
    by_cases e : i = n
    · subst i
      simp only [↓reduceIte]
      rw [model n lt]
      exact reads _ _ _ _ fun j hj => prior j (earlier n lt j hj)
    · simp [e, prior i (by omega)]

theorem output_bits (g : Nat → Node) (pins initial reference : Bits) (n width : Nat)
    (driver : Nat → Nat) (connected : ∀ i < width, driver i < n)
    (earlier : ∀ i < n, ∀ j ∈ (g i).inputs, j < i)
    (model : ∀ i < n, reference i = (g i).eval pins reference) :
    value (fun j => scan g pins initial n (driver j)) width =
      value (fun j => reference (driver j)) width := by
  induction width with
  | zero => rfl
  | succ width ih =>
    rw [value, value, ih (fun i h => connected i (by omega)),
      forward g pins initial reference n earlier model _ (connected width (by omega))]

end Sator.LayoutLogic
