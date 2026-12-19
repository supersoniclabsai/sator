import Std

/-! Order-sensitive recursive work. A binary operation need not be
    associative and a shorter branch may terminate before its neighbours. -/
namespace Sator.OrderedTree

inductive Tree (α : Type) where
  | tip (v : α)
  | fork (l r : Tree α)

variable {α : Type} (op : α → α → α)

def eval : Tree α → α
  | .tip v => v
  | .fork l r => op (eval l) (eval r)

def height : Tree α → Nat
  | .tip _ => 0
  | .fork l r => 1 + max (height l) (height r)

def allocated : Tree α → Nat → Nat
  | .tip _, _ => 1
  | .fork l r, n =>
    if n ≤ 1 then 1 else allocated l (n - n/2) + allocated r (n/2)

theorem bounded (t : Tree α) (n : Nat) (pos : 0 < n) : allocated t n ≤ n := by
  induction t generalizing n with
  | tip => rw [allocated]; omega
  | fork l r hl hr =>
    rw [allocated]
    split
    · omega
    · exact Nat.le_trans (Nat.add_le_add (hl (n - n/2) (by omega)) (hr (n/2) (by omega))) (by omega)

-- The left and right halves are allowed to finish in either order.
def schedule (rightFirst : Nat → Bool) : Tree α → Nat → α
  | .tip v, _ => v
  | .fork l r, n =>
    if n ≤ 1 then eval op (.fork l r)
    else if rightFirst n then
      let b := schedule rightFirst r (n/2)
      let a := schedule rightFirst l (n - n/2)
      op a b
    else op (schedule rightFirst l (n - n/2)) (schedule rightFirst r (n/2))

theorem ordered (order : Nat → Bool) (t : Tree α) (n : Nat) :
    schedule op order t n = eval op t := by
  induction t generalizing n with
  | tip => rfl
  | fork l r hl hr => simp [schedule, hl, hr, eval]

abbrev Record (α : Type) := α × Nat

def merge (d : Nat) (l r : Record α) : Record α :=
  if l.2 ≤ d then l else (op l.1 r.1, d)

-- A frontier is a function of the lane number. A completed leaf is
-- replicated in all descendants, retaining its actual depth.
def row : Tree α → Nat → Nat → Nat → Record α
  | .tip v, d, _, _ => (v, d)
  | .fork l r, d, 0, _ => (eval op (.fork l r), d)
  | .fork l r, d, k+1, i =>
    if i < 2^k then row l (d+1) k i else row r (d+1) k (i - 2^k)

-- Device paths visit one child at a time. No internal node may be
-- evaluated as a leaf when the depth counter runs out.
def descend : Tree α → Nat → Nat → Nat → Option (Record α)
  | .tip v, d, _, _ => some (v,d)
  | .fork _ _, _, 0, _ => none
  | .fork l r, d, k+1, i =>
      if i < 2^k then descend l (d+1) k i else descend r (d+1) k (i - 2^k)

theorem leaf (t : Tree α) (d k i : Nat) (bound : height t ≤ k) :
    descend t d k i = some (row op t d k i) := by
  induction t generalizing d k i with
  | tip => simp [descend, row]
  | fork l r hl hr =>
    rw [height] at bound
    cases k with
    | zero => omega
    | succ k =>
      rw [descend, row]
      split
      · exact hl _ _ _ (by omega)
      · exact hr _ _ _ (by omega)

theorem adjacent (t : Tree α) (d k i : Nat) (hi : i < 2^k) :
    merge op (d+k) (row op t d (k+1) (2*i)) (row op t d (k+1) (2*i+1)) =
      row op t d k i := by
  induction k generalizing d t i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    cases t with
    | tip => simp [merge, row]
    | fork l r =>
      have root (s : Tree α) : row op s (d+1) 0 0 = (eval op s, d+1) := by
        cases s <;> rfl
      simp [row, merge, root, eval]
  | succ k ih =>
    cases t with
    | tip => simp [row, merge]
    | fork l r =>
      rw [row, row, row, Nat.pow_succ]
      rw [Nat.pow_succ] at hi
      by_cases h : i < 2^k
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h,
            show d + (k+1) = d+1+k by omega]
        exact ih l (d+1) i h
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h,
            show d + (k+1) = d+1+k by omega,
            show 2*i-2^k*2 = 2*(i-2^k) by omega,
            show 2*i+1-2^k*2 = 2*(i-2^k)+1 by omega]
        exact ih r (d+1) (i-2^k) (by omega)

def reduce : Nat → (Nat → Record α) → Record α
  | 0, xs => xs 0
  | k+1, xs => reduce k (fun i => merge op k (xs (2*i)) (xs (2*i+1)))

theorem reconstruct (t : Tree α) (k : Nat) (xs : Nat → Record α)
    (exactRow : ∀ i, i < 2^k → xs i = row op t 0 k i) :
    reduce op k xs = (eval op t, 0) := by
  induction k generalizing xs with
  | zero =>
    rw [reduce, exactRow 0 (by decide)]
    cases t <;> rfl
  | succ k ih =>
    rw [reduce]
    apply ih
    intro i hi
    rw [Nat.pow_succ] at exactRow
    rw [exactRow _ (by omega), exactRow _ (by omega)]
    simpa using adjacent op t 0 k i hi

theorem complete (t : Tree α) (k : Nat) (bound : height t ≤ k) :
    ∃ xs, (∀ i, i < 2^k → descend t 0 k i = some (xs i)) ∧
      reduce op k xs = (eval op t, 0) :=
  ⟨row op t 0 k, fun i _ => leaf op t 0 k i bound,
    reconstruct op t k _ (fun _ _ => rfl)⟩

end Sator.OrderedTree

namespace Sator.OrderedTree
variable {α : Type}

inductive Step where
  | sub (byN : Nat)
  | divide (byN : Nat)

def allowed (base : Nat) : Step → Prop
  | .sub n => 0 < n ∧ n ≤ base + 1
  | .divide n => 1 < n

def next : Step → Nat → Nat
  | .sub n, x => x - n
  | .divide n, x => x / n

theorem decreases {base x : Nat} {s : Step} (ok : allowed base s) (live : base < x) :
    next s x < x := by
  cases s <;> simp only [allowed, next] at *
  · omega
  · exact Nat.div_lt_self (by omega) ok

theorem no_wrap {base n x : Nat} (ok : allowed base (.sub n)) (live : base < x) :
    n ≤ x := by
  simp only [allowed] at ok
  omega

theorem monotone (s : Step) {x y : Nat} (le : x ≤ y) : next s x ≤ next s y := by
  cases s
  · exact Nat.sub_le_sub_right le _
  · exact Nat.div_le_div_right le

-- `fits` expresses the stopping test made by the host when it repeatedly
-- advances the larger of the two children from an upper bound.
def fits (base : Nat) (l r : Step) : Nat → Nat → Prop
  | 0, n => n ≤ base
  | k+1, n => n ≤ base ∨ fits base l r k (max (next l n) (next r n))

inductive Shape (base : Nat) (l r : Step) : Nat → Tree α → Prop where
  | tip {n : Nat} {v : α} : n ≤ base → Shape base l r n (.tip v)
  | fork {n : Nat} {a b : Tree α} : base < n →
      Shape base l r (next l n) a → Shape base l r (next r n) b →
      Shape base l r n (.fork a b)

theorem depth_limit {base n limit k : Nat} {l r : Step} {t : Tree α}
    (shape : Shape base l r n t) (bound : n ≤ limit) (stop : fits base l r k limit) :
    height t ≤ k := by
  induction shape generalizing limit k with
  | tip => simp [height]
  | @fork n a b live _ _ hl hr =>
    cases k with
    | zero =>
      rw [fits] at stop
      omega
    | succ k =>
      rw [fits] at stop
      obtain h | h := stop
      · omega
      have x := hl (Nat.le_trans (monotone l bound) (Nat.le_max_left _ _)) h
      have y := hr (Nat.le_trans (monotone r bound) (Nat.le_max_right _ _)) h
      rw [height]
      omega

theorem stage (op : α → α → α) {base n k : Nat} {l r : Step} {t : Tree α}
    (shape : Shape base l r n t) (stop : fits base l r k n) (cut : k ≤ 16) :
    2^k ≤ 65536 ∧ ∃ xs, (∀ i, i < 2^k → descend t 0 k i = some (xs i)) ∧
      reduce op k xs = (eval op t, 0) := by
  constructor
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) cut
  · exact complete op t k (depth_limit shape (Nat.le_refl _) stop)

end Sator.OrderedTree
