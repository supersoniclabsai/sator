import Std

namespace Sator.LocalPtx

inductive Space where | thread | global deriving DecidableEq
structure View where
  space : Space
  lane : Nat
  offset : Nat
  length : Nat

def privateTo (lane : Nat) (v : View) := v.space = .thread ∧ v.lane = lane

theorem swap {x y : View} {owner : Nat}
    (a : privateTo owner x) (b : privateTo owner y) :
    privateTo owner (y,x).1 ∧ privateTo owner (y,x).2 := ⟨b,a⟩

theorem disjoint {x y : View} {i j : Nat} (a : privateTo i x) (b : privateTo j y)
    (sep : i ≠ j) : x.lane ≠ y.lane := by
  rw [a.2,b.2]
  exact sep

def valid (v : View) (capacity : Nat) := v.offset + v.length ≤ capacity

def access (v : View) (index : Nat) (memory : Nat → α) :=
  if index < v.length then some (memory (v.offset + index)) else none

theorem specialize (v : View) {capacity lane : Nat}
    (owner : privateTo lane v) (allocated : valid v capacity)
    (generic localMem : Nat → α)
    (same : ∀ i < capacity, v.space = .thread → v.lane = lane → generic i = localMem i) (index : Nat) :
    access v index generic = access v index localMem := by
  unfold access valid at *
  split
  · rw [same _ (by omega) owner.1 owner.2]
  · rfl

theorem aligned {base : Nat} (ok : base % 4 = 0) (group : Nat) :
    (4 * (base + group * 4)) % 16 = 0 := by omega

theorem full_vector {n group item : Nat} (ready : group < n / 4) (lane : item < 4) :
    group * 4 + item < n := by omega

theorem unique_vector {a b i j : Nat} (x : i < 4) (y : j < 4)
    (h : a*4+i = b*4+j) : a = b ∧ i = j := by omega

theorem coverage {n i : Nat} (live : i < n) :
    (i/4 < n/4 ∧ (i/4)*4+i%4 = i ∧ i%4 < 4) ∨
    (n/4*4 ≤ i ∧ i < n) := by omega

def fill (n : Nat) (x : α) := List.replicate n x

theorem same_values (n : Nat) (x : α) :
    fill (n/4*4) x ++ fill (n%4) x = fill n x := by
  unfold fill
  have join (a b : Nat) : List.replicate a x ++ List.replicate b x =
      List.replicate (a+b) x := by
    induction a with
    | zero => simp
    | succ a ih => simp [Nat.succ_add,List.replicate_succ,ih]
  rw [join,show n/4*4+n%4 = n by omega]

#print axioms swap
#print axioms disjoint
#print axioms specialize
#print axioms aligned
#print axioms full_vector
#print axioms unique_vector
#print axioms coverage
#print axioms same_values
end Sator.LocalPtx
