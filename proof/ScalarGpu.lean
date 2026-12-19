import TensorDriver

/-! Scalar GPU columns, host validation and the publication boundary. -/
namespace Sator.ScalarGpu
open Sator.GpuImage Sator.TensorDriver

def slot (n i j : Nat) := i*n+j

theorem inside {arity n i j : Nat} (row : i < arity) (lane : j < n) :
    slot n i j < arity*n := by
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right n row)
  unfold slot
  rw [Nat.succ_mul]
  omega

theorem recover {n j : Nat} (i : Nat) (lane : j < n) :
    slot n i j / n = i ∧ slot n i j % n = j := by
  have pos : 0 < n := by omega
  simp [slot, Nat.add_comm (i*n), Nat.add_mul_div_right _ _ pos,
    Nat.div_eq_of_lt lane, Nat.mod_eq_of_lt lane]

theorem distinct {n i j k l : Nat} (a : j < n) (b : l < n)
    (eq : slot n i j = slot n k l) : i = k ∧ j = l := by
  have x := recover i a
  have y := recover k b
  rw [eq] at x
  exact ⟨x.1.symm.trans y.1,x.2.symm.trans y.2⟩

theorem allocation {arity n : Nat} (checked : arity ≤ 2^20) (lanes : n < 2^32) :
    (arity*n+n)*4 < 2^64 := by
  have := Nat.mul_le_mul checked (Nat.le_of_lt lanes)
  omega

theorem disjoint {arity n i j : Nat} (row : i < arity) (lane : j < n)
    (out : Nat) (valid : out < n) :
    slot n i j * 4 + 3 < (arity*n + out)*4 ∧
    (arity*n + out)*4 + 3 < (arity*n+n)*4 := by
  have := inside row lane
  omega

theorem launch {n : Nat} (positive : 0 < n) (small : n < 2^32) :
    0 < (n+127)/128 ∧ (n+127)/128 < 2^32 ∧
    n ≤ (n+127)/128*128 ∧ (n+127)/128*128 < n+128 := by omega

theorem dispatch {n i : Nat} (live : i < n) :
    i/128 < (n+127)/128 ∧ i%128 < 128 ∧ i/128*128+i%128 = i := by omega

theorem decimal (v : Nat) {digit : Nat} (d : digit < 10) :
    v ≤ (4294967295-digit)/10 ↔ 10*v + digit < 2^32 := by omega

def valid (arity n : Nat) (bits : Nat → Bool) (m : Nat → Nat) : Prop :=
  ∀ i < arity, bits i = true → ∀ j < n, m (slot n i j) ≤ 1

theorem booleans {arity n : Nat} {bits : Nat → Bool} {m : Nat → Nat} :
    valid arity n bits m ↔
    ∀ j < n, ∀ i < arity, bits i = true → m (slot n i j) = 0 ∨ m (slot n i j) = 1 := by
  constructor
  · intro h j hj i hi bit
    have := h i hi bit j hj
    omega
  · intro h i hi bit j hj
    have := h j hj i hi bit
    omega

theorem columns {α : Type} (n : Nat) (data : Nat → Nat → α)
    (run : (Nat → α) → α) (j : Nat) (live : j < n) :
    run (fun i => data (slot n i j / n) (slot n i j % n)) = run (fun i => data i j) := by
  congr 1
  funext i
  rw [(recover i live).1, (recover i live).2]

def held (count : Nat) : List Resource :=
  ([Resource.primary, .pushed, .loaded, .arena].take count).reverse

theorem restored (count : Nat) (acquired : 2 ≤ count) :
    held count = ([Resource.loaded, .arena].take (count-2)).reverse ++ [.pushed,.primary] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le acquired
  rw [Nat.add_comm, Nat.add_sub_cancel]
  simp [held,List.take]

def finish (old : α) (candidate : Option α) (sync validResult : Bool)
    (drop : Resource → Bool) (count : Nat) : α :=
  publish old candidate (sync && validResult && (unwind drop (held count)).2)

theorem failure (old : α) (candidate : Option α) (sync validResult : Bool)
    (drop : Resource → Bool) (count : Nat)
    (fail : candidate = none ∨ sync = false ∨ validResult = false ∨
      ∃ r ∈ held count, drop r = false) :
    finish old candidate sync validResult drop count = old := by
  apply atomic
  rcases fail with h|h|h|⟨r,live,h⟩
  · exact Or.inl h
  · simp [h]
  · simp [h]
  · right
    have bad : (unwind drop (held count)).2 = false := by
      apply Bool.eq_false_iff.mpr
      intro success
      have := (attempts drop _).2.mp success r live
      simp [h] at this
    simp [bad]

theorem success (old result : α) (drop : Resource → Bool) (count : Nat)
    (ok : ∀ r ∈ held count, drop r = true) :
    finish old (some result) true true drop count = result := by
  simp [finish,publish,(attempts drop _).2.mpr ok]

#print axioms inside
#print axioms recover
#print axioms distinct
#print axioms allocation
#print axioms disjoint
#print axioms launch
#print axioms dispatch
#print axioms decimal
#print axioms booleans
#print axioms columns
#print axioms restored
#print axioms failure
#print axioms success
end Sator.ScalarGpu
