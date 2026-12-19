import LayoutLogic
import TensorEngine

/-! Substituting the live drivers of the scalar cells, then reducing groups
    of four comparisons into a row. The hypotheses on the two primitive
    functions describe the truth tables checked by the program. -/
namespace Sator.LayoutRow
open TensorEngine
open LayoutLogic (Node value bit)

def pinId (tile port pos : Nat) := 64 * port + 4 * tile + pos

theorem pin_bounds {tile port pos : Nat} (t : tile < 16) (p : port < 2) (b : pos < 4) :
    pinId tile port pos < 128 ∧ pinId tile port pos / 64 = port ∧
    pinId tile port pos % 64 = 4 * tile + pos := by
  unfold pinId
  omega

theorem pin_unique {i j p q a b : Nat} (hi : i < 16) (hj : j < 16)
    (ha : a < 4) (hb : b < 4) :
    pinId i p a = pinId j q b ↔ i = j ∧ p = q ∧ a = b := by
  unfold pinId
  omega

theorem in_place {j future : Nat} (order : j < future) :
    7 * j + 6 < 7 * (2 * future) ∧ 7 * j + 6 < 7 * (2 * future + 1) := by
  omega

theorem slots {j active : Nat} (pair : j < active / 2) (cap : active ≤ 16) :
    7 * (2 * j + 1) + 6 < 16 * 7 ∧ 7 * j + 6 < 16 * 7 := by omega

-- A scalar pin can be replaced by any prior driver, including constant
-- zero. Other gates read the relocated IDs of their own inputs.
def substitute (bind rename : Nat → Nat) : Node → Node
  | .pin i => .pin (bind i)
  | node => node.rename rename

theorem instantiate (g : Nat → Node) (pins localState globalState : Bits)
    (bind rename : Nat → Nat) (n : Nat)
    (inputs : ∀ i, pins i = globalState (bind i))
    (source : ∀ i < n, localState i = (g i).eval pins localState)
    (emitted : ∀ i < n, globalState (rename i) =
      (substitute bind rename (g i)).eval globalState globalState)
    (earlier : ∀ i < n, ∀ j ∈ (g i).inputs, j < i)
    (i : Nat) (hi : i < n) : globalState (rename i) = localState i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have transfer (j : Nat) (used : j ∈ (g i).inputs) : globalState (rename j) = localState j := by
      have lt := earlier i hi j used
      exact ih j lt (Nat.lt_trans lt hi)
    rw [emitted i hi, source i hi]
    cases eq : g i with
    | literal b => rfl
    | pin p => exact (inputs p).symm
    | neg j =>
      have first := transfer j (by simp [eq, Node.inputs])
      simp [substitute, Node.eval, Node.rename, first]
    | binary op j k =>
      have first := transfer j (by simp [eq, Node.inputs])
      have second := transfer k (by simp [eq, Node.inputs])
      simp [substitute, Node.eval, Node.rename, first, second]

def pad (n : Nat) (x : Bits) : Bits := fun i => if i < n then x i else false

theorem zero_extend (x : Bits) (n k : Nat) : value (pad n x) (n + k) = value x n := by
  induction k with
  | zero =>
    suffices keep : ∀ m ≤ n, value (pad n x) m = value x m from keep n (by omega)
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih => simp [value, ih (by omega), pad, show m < n by omega]
  | succ k ih =>
    rw [Nat.add_succ, value, ih]
    simp [pad, bit, show ¬ n + k < n by omega]

theorem narrow (x : Bits) {n m : Nat} (le : n ≤ m) (fits : value x m < 2^n) :
    value x n = value x m := by
  have t := LayoutLogic.truncate x n (m-n)
  rw [Nat.add_sub_of_le le, Nat.mod_eq_of_lt fits] at t
  exact t.symm

abbrev Cell := Bits → Bits → Bits

def leafInput (x : Bits) (j : Nat) : Bits := fun i => x (4*j + i)

theorem leaf_count (x w : Bits) (j n : Nat) :
    count (agree (leafInput x j) (leafInput w j)) 0 n = count (agree x w) (4*j) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, count, ih, Nat.zero_add]
    rfl

variable (leaf merge : Cell)

def linked (x w : Bits) : Nat → Nat → Bits
  | 0, j => leaf (leafInput x j) (leafInput w j)
  | k + 1, j =>
    merge (pad (width k) (linked x w k (2*j)))
          (pad (width k) (linked x w k (2*j+1)))

def LeafOK := ∀ x w, value (leaf x w) 32 = count (agree x w) 0 4
def MergeOK := ∀ x w, value (merge x w) 32 = value x 6 + value w 6

theorem exact_row (ok₀ : LeafOK leaf) (ok₁ : MergeOK merge) (x w : Bits)
    (k j : Nat) (bound : k ≤ 4) :
    value (linked leaf merge x w k j) (width k) = count (agree x w) (j * span k) (span k) := by
  induction k generalizing j with
  | zero =>
    have full : value (linked leaf merge x w 0 j) 32 =
        count (agree x w) (j * span 0) (span 0) := by
      rw [linked, ok₀, leaf_count]
      simp [span, Nat.mul_comm]
    rw [narrow _ (m := 32) (by decide) (by rw [full]; exact fits _ _ _), full]
  | succ k ih =>
    have width6 : width k ≤ 6 := by unfold width; omega
    have pad6 (x : Bits) : value (pad (width k) x) 6 = value x (width k) := by
      have use := zero_extend x (width k) (6 - width k)
      rwa [Nat.add_sub_of_le width6] at use
    have full : value (linked leaf merge x w (k+1) j) 32 =
        count (agree x w) (j * span (k+1)) (span (k+1)) := by
      have twice : span (k+1) = span k + span k := by
        simp only [span, Nat.pow_succ, Nat.mul_two, Nat.mul_add]
      have left : 2 * j * span k = j * span (k+1) := by
        rw [twice, Nat.mul_add, Nat.two_mul, Nat.add_mul]
      rw [linked, ok₁, pad6, pad6, ih _ (by omega), ih _ (by omega)]
      rw [Nat.add_mul, Nat.one_mul, left, ← partition, ← twice]
    rw [narrow _ (m := 32) (by unfold width; omega) (by rw [full]; exact fits _ _ _), full]

theorem bipolar_row (ok₀ : LeafOK leaf) (ok₁ : MergeOK merge) (x w : Bits)
    (k : Nat) (bound : k ≤ 4) :
    2 * (value (linked leaf merge x w k 0) (width k) : Int) - span k =
      bipolar (agree x w) 0 (span k) := by
  rw [exact_row leaf merge ok₀ ok₁ x w k 0 bound, Nat.zero_mul, bipolar_score]

theorem full_64 (ok₀ : LeafOK leaf) (ok₁ : MergeOK merge) (x w : Bits) :
    value (linked leaf merge x w 4 0) 7 = count (agree x w) 0 64 :=
  exact_row leaf merge ok₀ ok₁ x w 4 0 (by decide)

#print axioms pin_bounds
#print axioms pin_unique
#print axioms in_place
#print axioms slots
#print axioms instantiate
#print axioms zero_extend
#print axioms narrow
#print axioms leaf_count
#print axioms exact_row
#print axioms bipolar_row
#print axioms full_64

end Sator.LayoutRow
