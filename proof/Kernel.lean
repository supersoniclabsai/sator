import Std

/-! The state carried through a successful kernel activation. A checked
    write needs an in-range index. Each successful step consumes its input.
    An independently partitioned map is observed in input index order. -/
namespace Sator.Kernel

variable {α β σ : Type}

structure Buffer (α : Type) where
  size : Nat
  atIndex : Nat → α

def write (b : Buffer α) (i : Nat) (v : α) : Option (Buffer α) :=
  if i < b.size then some ⟨b.size, fun j => if j = i then v else b.atIndex j⟩
  else none

theorem checked {b c : Buffer α} {i : Nat} {v : α}
    (ok : write b i v = some c) :
    i < b.size ∧ b.size = c.size ∧ c.atIndex i = v ∧
      ∀ j, j ≠ i → c.atIndex j = b.atIndex j := by
  simp [write] at ok
  obtain ⟨h, rfl⟩ := ok
  exact ⟨h, rfl, by simp, fun j ne => by simp [ne]⟩

theorem rejected (b : Buffer α) (i : Nat) (v : α) :
    write b i v = none ↔ b.size ≤ i := by simp [write]

theorem exclusive (b : Buffer α) {i j : Nat} (x y : α) (ne : i ≠ j) :
    (write b i x).bind (fun c => write c j y) =
    (write b j y).bind (fun c => write c i x) := by
  by_cases hi : i < b.size <;> by_cases hj : j < b.size <;> simp [write, hi, hj]
  funext k
  split <;> split <;> grind

inductive Trace (step : σ → σ → Prop) : σ → σ → Prop where
  | stop : Trace step s s
  | next : step s t → Trace step t u → Trace step s u

theorem invariant {P : σ → Prop} {step : σ → σ → Prop}
    (pres : ∀ a b, P a → step a b → P b) {s t : σ}
    (run : Trace step s t) (init : P s) : P t := by
  induction run with
  | stop => exact init
  | next h _ ih => exact ih (pres _ _ init h)

theorem counted (f : σ → Nat → σ) (p : σ → Nat → Prop) (lo n : Nat) (s : σ)
    (start : p s lo)
    (one : ∀ t i, lo ≤ i → i < lo+n → p t i → p (f t i) (i+1)) :
    p ((List.range' lo n).foldl f s) (lo+n) := by
  induction n generalizing lo s with
  | zero => simpa using start
  | succ n ih =>
    simp only [List.range'_succ, List.foldl_cons]
    rw [show lo+n.succ = lo+1+n by omega]
    apply ih
    · exact one s lo (by omega) (by omega) start
    · intro t i hl hi
      exact one t i (by omega) (by omega)

theorem map_chunks (f : α → β) (chunks : List (List α)) :
    (chunks.map (List.map f)).flatten = chunks.flatten.map f := by
  induction chunks with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

abbrev Word := BitVec 32
def total (f : α → Word) (xs : List α) : Word :=
  xs.foldl (fun a x => a + f x) 0

theorem initial (x : Word) : (0 : Word) + x = x := BitVec.zero_add x

theorem accumulate (f : α → Word) (xs : List α) (seed : Word) :
    xs.foldl (fun a x => a + f x) seed = seed + total f xs := by
  unfold total
  induction xs generalizing seed with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, initial]
    rw [ih (seed + f x), ih (f x), BitVec.add_assoc]

theorem sum_chunks (f : α → Word) (chunks : List (List α)) :
    total id (chunks.map (total f)) = total f chunks.flatten := by
  induction chunks with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, total, List.foldl_append,
      List.foldl_cons, id_eq, initial]
    exact (accumulate id (xs.map (total f)) (total f x)).trans
      ((congrArg (total f x + ·) ih).trans (accumulate f xs.flatten (total f x)).symm)

theorem same_answer (f : α → Word) {xs : List α} (cs ds : List (List α))
    (a : cs.flatten = xs) (b : ds.flatten = xs) :
    total id (cs.map (total f)) = total id (ds.map (total f)) := by
  rw [sum_chunks, sum_chunks, a, b]

theorem bounded_shift (n : Nat) : n % 32 < 32 := Nat.mod_lt _ (by decide)

#print axioms checked
#print axioms rejected
#print axioms exclusive
#print axioms invariant
#print axioms counted
#print axioms map_chunks
#print axioms same_answer
#print axioms bounded_shift
end Sator.Kernel
