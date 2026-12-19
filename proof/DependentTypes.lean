import Std

/-! Checked dimensions, word-valued arguments and local obligations for
    finite indices. The contract of a method holds on successful entry.
    No result of the program or user-authored tactic enters this model. -/
namespace Sator.DependentTypes

abbrev cap : Nat := 4294967296

def word (a : Nat) : Nat := a % cap
def add (a b : Nat) : Nat := word (a + b)
def mul (a b : Nat) : Nat := word (a * b)
def fits (n : Nat) : Option Nat := if n < cap then some n else none

theorem checked {n k : Nat} : fits n = some k ↔ n < cap ∧ n = k := by
  simp [fits]
theorem overflow (n : Nat) : fits n = none ↔ cap ≤ n := by
  simp [fits]
theorem exact_word {a : Nat} (h : a < cap) : word a = a :=
  Nat.mod_eq_of_lt h
theorem add_comm (a b : Nat) : add a b = add b a := by
  simp only [add, Nat.add_comm]
theorem mul_comm (a b : Nat) : mul a b = mul b a := by
  simp only [mul, Nat.mul_comm]

inductive Dim where
  | val (n : Nat)
  | var (i : Nat)
  | sum (a b : Dim)
  | product (a b : Dim)
  deriving DecidableEq

abbrev Env := Nat → Nat

namespace Dim

def eval (ρ : Env) : Dim → Nat
  | val n => word n
  | var i => word (ρ i)
  | sum a b => add (eval ρ a) (eval ρ b)
  | product a b => mul (eval ρ a) (eval ρ b)

def validate (ρ : Env) : Dim → Option Nat
  | val n => fits n
  | var i => fits (ρ i)
  | sum a b => do fits ((← validate ρ a) + (← validate ρ b))
  | product a b => do fits ((← validate ρ a) * (← validate ρ b))

def replace (σ : Nat → Dim) : Dim → Dim
  | val n => val n
  | var i => σ i
  | sum a b => sum (replace σ a) (replace σ b)
  | product a b => product (replace σ a) (replace σ b)

theorem bounded (ρ : Env) (t : Dim) : eval ρ t < cap := by
  cases t <;> exact Nat.mod_lt _ (by decide : 0 < cap)

theorem substitute (ρ : Env) (σ : Nat → Dim) (t : Dim) :
    eval ρ (replace σ t) = eval (fun i => eval ρ (σ i)) t := by
  induction t with
  | val => rfl
  | var i => exact (exact_word (bounded ρ (σ i))).symm
  | sum _ _ ha hb | product _ _ ha hb => simp only [replace, eval, ha, hb]

theorem success (ρ : Env) (t : Dim) {v : Nat} (h : validate ρ t = some v) :
    v < cap ∧ eval ρ t = v := by
  induction t generalizing v with
  | val _ | var _ =>
    obtain ⟨lt, rfl⟩ := checked.mp h
    exact ⟨lt, exact_word lt⟩
  | sum a b ha hb | product a b ha hb =>
    cases hx : validate ρ a <;> cases hy : validate ρ b <;> simp [validate, hx, hy] at h
    obtain ⟨lt, rfl⟩ := checked.mp h
    refine ⟨lt, ?_⟩
    simp only [eval, (ha hx).2, (hb hy).2]
    exact exact_word lt

theorem call (ρ : Env) (σ : Nat → Dim) (t : Dim) {v : Nat}
    (h : validate (fun i => eval ρ (σ i)) t = some v) :
    eval ρ (replace σ t) = v := by
  rw [substitute]
  exact (success _ _ h).2

theorem overflow_before_zero (ρ : Env) (t : Dim) (h : validate ρ t = none) :
    validate ρ (product (val 0) t) = none := by
  simp [validate, h, fits, cap]

end Dim

-- The erased pair retains both its observed words.
abbrev Package := Σ n : Nat, Fin n
def erase (p : Package) := (p.1, p.2.val)
def Packed (n i : Nat) : Prop := ∃ p : Package, erase p = (n, i)
def FiniteAt (i n : Nat) : Prop := ∃ j : Fin n, j.val = i
def SafeAt (i n : Nat) : Prop := ∀ (α : Type) (xs : Vector α n), i < xs.toArray.size
def Shape (m n : Nat) : Prop := ∀ (α : Type) (xs : Vector α m), xs.toArray.size = n

variable {i j n m r c w k : Nat}

theorem introduce (h : i < n) : FiniteAt i n := ⟨⟨i, h⟩, rfl⟩
theorem eliminate (h : FiniteAt i n) : i < n := by
  obtain ⟨j, rfl⟩ := h
  exact j.isLt
theorem pack (h : i < n) : Packed n i := ⟨⟨n, ⟨i, h⟩⟩, rfl⟩
theorem unpack (h : Packed n i) : i < n := by
  obtain ⟨⟨n, j⟩, e⟩ := h
  cases e
  exact j.isLt
theorem impossible (i : Nat) : ¬ Packed 0 i := fun h => Nat.not_lt_zero _ (unpack h)

theorem read (h : i < n) : SafeAt i n := fun _ xs => by simpa using h
theorem same (h : m = n) : Shape m n := fun _ xs => by simpa using h
theorem normalized {via : Nat} (a : m = via) (b : n = via) : Shape m n :=
  same (a.trans b.symm)
theorem checked_add {v : Nat} (h : fits (m + n) = some v) :
    m + n < cap ∧ add m n = v := by
  obtain ⟨lt, rfl⟩ := checked.mp h
  exact ⟨lt, exact_word lt⟩
theorem checked_mul {v : Nat} (h : fits (m * n) = some v) :
    m * n < cap ∧ mul m n = v := by
  obtain ⟨lt, rfl⟩ := checked.mp h
  exact ⟨lt, exact_word lt⟩
theorem transport (xs : Vector α n) (h : i < n) (v : α) :
    (xs.set i v h).toArray.size = xs.toArray.size := by simp
theorem lookup (p : Package) (xs : Vector α p.1) :
    xs.toArray[(erase p).2]? = some (xs.get p.2) := by
  rw [getElem?_pos xs.toArray (erase p).2 (by simp [erase])]
  rfl

theorem adapt (h : i < n) (a : i = j) (b : n = m) : j < m := a ▸ b ▸ h

theorem add_eq (a : i = j) (b : n = m) : add i n = add j m := by rw [a, b]
theorem add_flip (a : i = j) (b : n = m) : add i n = add m j := by rw [a, b, add_comm]
theorem mul_eq (a : i = j) (b : n = m) : mul i n = mul j m := by rw [a, b]
theorem mul_flip (a : i = j) (b : n = m) : mul i n = mul m j := by rw [a, b, mul_comm]
theorem mod_eq (a : i = j) (b : n = m) : i % n = j % m := by rw [a, b]

theorem less (h : decide (i < n) = true) : i < n := of_decide_eq_true h
theorem greater (h : decide (n > i) = true) : i < n := of_decide_eq_true h
theorem not_ge (h : decide (i ≥ n) = false) : i < n := by
  have := of_decide_eq_false h
  omega
theorem not_le (h : decide (n ≤ i) = false) : i < n := by
  have := of_decide_eq_false h
  omega
theorem ranged (h : i ∈ List.range n) : i < n := List.mem_range.mp h
theorem remainder (x : Nat) (h : n ≠ 0) : x % n < n :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero h)
theorem widen (h : i < m) (le : m ≤ n) : i < n := Nat.lt_of_lt_of_le h le
theorem prefix_index (h : i < m) (fit : m + n < cap) : i < add m n := by
  rw [add, exact_word fit]
  omega
theorem offset (h : i < n) (fit : m + n < cap) : add m i < add m n := by
  rw [add, exact_word (show m + i < cap by omega), add, exact_word fit]
  omega

theorem matrix (row : r < n) (col : c < w) (fit : n * w < cap) :
    add (mul r w) c < mul n w := by
  have lt : r * w + c < n * w := by
    have lt : r * w + c < (r + 1) * w := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left col _
    exact Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_right w row)
  rw [mul, exact_word (show r * w < cap by omega), add,
      exact_word (show r * w + c < cap by omega), mul, exact_word fit]
  exact lt

theorem constant_offset (h : i < n - m) (le : m ≤ n) (fit : n < cap) : add m i < n := by
  rw [add, exact_word (show m + i < cap by omega)]
  omega

theorem constant_matrix (row : r < n / w) (col : c < w) (fit : n < cap) :
    add (mul r w) c < n := by
  have within : (n / w) * w ≤ n := Nat.div_mul_le_self _ _
  have fits := Nat.lt_of_le_of_lt within fit
  have lt := matrix row col fits
  have eq : mul (n / w) w = (n / w) * w := exact_word fits
  rw [eq] at lt
  exact Nat.lt_of_lt_of_le lt within

/-- A write to a different declaration cannot remove the active index. -/
theorem independent {a b : Nat} (ne : a ≠ b) (facts : Nat → Option Nat) :
    (fun k => if k = b then none else facts k) a = facts a := by simp [ne]

theorem uniform (f : Fin m → Vector α n) (row : Fin m) :
    (f row).toArray.size = n := Vector.size_toArray _

theorem uniform_access (f : Fin m → Vector α n) (row : Fin m) (h : i < n) :
    (f row).toArray[i]? = some ((f row).get ⟨i, h⟩) := by
  rw [getElem?_pos (f row).toArray i (by simpa using h)]
  rfl

theorem empty_map (f : Fin 0 → Vector α n) :
    ¬ ∃ row, i < (f row).toArray.size := by
  rintro ⟨row, _⟩
  exact Fin.elim0 row

def populate (xs : Vector α n) (edits : List (Fin n × α)) : Vector α n :=
  edits.foldl (fun acc p => acc.set p.1.val p.2 p.1.isLt) xs

theorem populated (xs : Vector α n) (edits : List (Fin n × α)) :
    (populate xs edits).toArray.size = xs.toArray.size := by simp

theorem last_write (xs : Vector α n) (edits : List (Fin n × α)) (atIndex : Fin n) (v : α) :
    (populate xs (edits ++ [(atIndex, v)]))[atIndex.val] = v := by
  simp [populate, List.foldl_append]

-- At a fixed input state a phase may require a bound before it can
-- run, and its success can justify further bounds in a later phase.
structure Phase where
  needs : Prop
  completes : Prop

def inOrder (first second : Phase) : Prop :=
  first.needs ∧ (first.completes → second.needs)

theorem either_order (a b : Phase) :
    (inOrder a b ∧ inOrder b a) ↔ a.needs ∧ b.needs := by
  exact ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h =>
    ⟨⟨h.1, fun _ => h.2⟩, ⟨h.2, fun _ => h.1⟩⟩⟩

theorem value_before_index (h : i < m) (ok : Prop) :
    inOrder ⟨True, ∃ v, fits (m + n) = some v⟩ ⟨SafeAt i (add m n), ok⟩ := by
  refine ⟨trivial, ?_⟩
  rintro ⟨v, entry⟩
  exact read (prefix_index h (checked_add entry).1)

theorem late_check :
    let check : Phase := ⟨True, 4294967295 + 2 < cap⟩
    let useIndex : Phase := ⟨1 < add 4294967295 2, True⟩
    inOrder check useIndex ∧ ¬inOrder useIndex check := by
  simp only [inOrder]
  decide

theorem guard_read (a : Vector α n) (h : decide (i < n) = true) :
    a.get ⟨i, less h⟩ = a.toArray[i]'(by simpa using less h) := rfl
theorem less_both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all
theorem neither {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b <;> simp_all

end Sator.DependentTypes
