import DependentTypes
import KernelCuda

/-! The inputs to one invocation are the observed data words and vector
    lengths after argument evaluation. This model checks both instruction
    choices against the source tree and connects lane status to publication. -/
namespace Sator.GpuDimensions
open DependentTypes

variable {x y : Nat}

theorem wide_bounds (hx : x < cap) (hy : y < cap) :
    x + y < 2^64 ∧ x * y < 2^64 := by
  have h := Nat.mul_le_mul (show x ≤ cap - 1 by omega) (show y ≤ cap - 1 by omega)
  constructor
  · unfold cap at hx hy
    omega
  · exact Nat.lt_of_le_of_lt h (by decide)

theorem carry (hx : x < cap) (hy : y < cap) :
    word (x + y) < x ↔ cap ≤ x + y := by
  unfold word
  by_cases h : cap ≤ x + y
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- PTX tests the low word of the sum against the left operand. -/
def narrowAdd (a b : Nat) : Option Nat :=
  let lo := word (a+b)
  if lo < a then none else some lo

theorem narrow_add (hx : x < cap) (hy : y < cap) :
    narrowAdd x y = fits (x + y) := by
  simp only [narrowAdd, carry hx hy, fits]
  split
  · next h => rw [ite_eq_right (by omega)]
  · next h => rw [ite_eq_left (by omega), exact_word (by omega)]

/-- Widened arithmetic compares the temporary against the largest U32
    before using its low word in another operation. -/
def wide (z : Nat) : Option Nat :=
  let temp := z % 2^64
  if temp > cap - 1 then none else some (word temp)

theorem wide_exact {z : Nat} (h : z < 2^64) : wide z = fits z := by
  simp only [wide, Nat.mod_eq_of_lt h, fits]
  have positive : 0 < cap := by decide
  split
  · next hz => rw [ite_eq_right (by omega)]
  · next hz => rw [ite_eq_left (by omega), exact_word (by omega)]

theorem wide_add (hx : x < cap) (hy : y < cap) :
    wide (x + y) = fits (x + y) :=
  wide_exact (wide_bounds hx hy).1

theorem wide_product (hx : x < cap) (hy : y < cap) :
    wide (x * y) = fits (x * y) :=
  wide_exact (wide_bounds hx hy).2

inductive Path where
  | ptx
  | cuda

def plus (p : Path) (a b : Nat) :=
  match p with
  | .ptx => narrowAdd a b
  | .cuda => wide (a + b)

def run (p : Path) (ρ : Env) : Dim → Option Nat
  | .val n => fits n
  | .var i => fits (ρ i)
  | .sum a b => do plus p (← run p ρ a) (← run p ρ b)
  | .product a b => do wide ((← run p ρ a) * (← run p ρ b))

theorem tree (p : Path) (ρ : Env) (t : Dim) : run p ρ t = t.validate ρ := by
  induction t with
  | val | var => rfl
  | sum a b ha hb =>
    simp only [run, Dim.validate, ha, hb]
    cases ea : a.validate ρ <;> cases eb : b.validate ρ <;> try rfl
    have hx := (Dim.success ρ a ea).1
    have hy := (Dim.success ρ b eb).1
    cases p
    · exact narrow_add hx hy
    · exact wide_add hx hy
  | product a b ha hb =>
    simp only [run, Dim.validate, ha, hb]
    cases ea : a.validate ρ <;> cases eb : b.validate ρ <;> try rfl
    exact wide_product (Dim.success ρ a ea).1 (Dim.success ρ b eb).1

theorem under_zero (p : Path) (ρ : Env) (t : Dim) (bad : t.validate ρ = none) :
    run p ρ (.product (.val 0) t) = none := by
  rw [tree, Dim.overflow_before_zero ρ t bad]

theorem observed_call (p : Path) (ρ : Env) (σ : Nat → Dim) (t : Dim) {v : Nat}
    (h : run p (fun i => (σ i).eval ρ) t = some v) :
    (t.replace σ).eval ρ = v := by
  rw [tree] at h
  exact Dim.call ρ σ t h

/-- The signature contains all computed parameter and result bounds. -/
def admitted (p : Path) (ρ : Env) (ts : List Dim) :=
  ts.all fun t => (run p ρ t).isSome

theorem all_bounds (p : Path) (ρ : Env) (ts : List Dim) :
    admitted p ρ ts = true ↔ ∀ t ∈ ts, ∃ v, t.validate ρ = some v := by
  simp [admitted, List.all_eq_true, tree, Option.isSome_iff_exists]

/-- Padding and unselected branches contribute no error. A previous
    failure in the same lane prevents the next invocation. -/
def lane (p : Path) (ρ : Env) (ts : List Dim) (n b t : Nat)
    (selected : Bool) (previous body : Nat) :=
  if b*128+t < n then
    if previous = 0 ∧ selected then
      if admitted p ρ ts then body else 3
    else previous
  else 0

theorem padding (p : Path) (ρ : Env) (ts : List Dim) {n b t : Nat}
    (inactive : n ≤ b*128+t) (selected : Bool) (body : Nat) :
    ¬ Kernel.Cuda.valid n 128 b t ∧ lane p ρ ts n b t selected 0 body = 0 := by
  exact ⟨Kernel.Cuda.padded_inactive inactive, ite_eq_right (by omega)⟩

theorem skipped (p : Path) (ρ : Env) (ts : List Dim) {n b t : Nat}
    (active : Kernel.Cuda.valid n 128 b t) (selected : Bool) (previous body : Nat)
    (skip : previous ≠ 0 ∨ selected = false) :
    lane p ρ ts n b t selected previous body = previous := by
  rcases skip with h | h <;> simp [lane, active.2.2, h]

theorem called (p : Path) (ρ : Env) (ts : List Dim) {n b t : Nat}
    (active : Kernel.Cuda.valid n 128 b t) (body : Nat) :
    lane p ρ ts n b t true 0 body =
      if ts.all (fun d => (d.validate ρ).isSome) then body else 3 := by
  simp [lane, active.2.2, admitted, tree]

def status (reports : List Nat) := (reports.filter (· != 0)).foldl max 0

theorem priority (reports : List Nat) (codes : ∀ i ∈ reports, i ≤ 3)
    (bad : 3 ∈ reports) : status reports = 3 := by
  have aux (xs : List Nat) (seed : Nat) (small : seed ≤ 3)
      (ok : ∀ i ∈ xs, i ≤ 3) (hit : seed = 3 ∨ 3 ∈ xs) : xs.foldl max seed = 3 := by
    induction xs generalizing seed with
    | nil => simpa using hit
    | cons a xs ih =>
      simp only [List.forall_mem_cons] at ok
      simp only [List.mem_cons] at hit
      rw [List.foldl_cons]
      apply ih _ (by omega) ok.2
      rcases hit with h | h | h
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr h
  rw [status, Kernel.Cuda.atomic_nonzero]
  exact aux reports 0 (by decide) codes (.inr bad)

theorem no_publication {α : Type} (reports : List Nat) (submit sync : Bool)
    (payload : α) {bad : Nat} (member : bad ∈ reports) (failure : bad ≠ 0) :
    Kernel.Cuda.publish submit sync [decide (status reports = 0)] payload = none := by
  have nonzero : status reports ≠ 0 := by
    rw [status, Kernel.Cuda.atomic_nonzero]
    intro h
    exact failure ((Kernel.Cuda.max_zero reports 0).mp h |>.2 bad member)
  apply Kernel.Cuda.no_partial
  simp [nonzero]

theorem failed_invocation {α : Type} (p : Path) (ρ : Env) (ts : List Dim)
    {n b t : Nat} (active : Kernel.Cuda.valid n 128 b t) {d : Dim}
    (bound : d ∈ ts) (bad : d.validate ρ = none)
    (body : Nat) (reports : List Nat) (codes : ∀ i ∈ reports, i ≤ 3)
    (collected : lane p ρ ts n b t true 0 body ∈ reports)
    (submit sync : Bool) (payload : α) :
    status reports = 3 ∧
      Kernel.Cuda.publish submit sync [decide (status reports = 0)] payload = none := by
  have reject : admitted p ρ ts ≠ true := by
    intro h
    obtain ⟨v, h'⟩ := (all_bounds p ρ ts).mp h d bound
    rw [bad] at h'
    contradiction
  have stopped : lane p ρ ts n b t true 0 body = 3 := by
    simp [lane, active.2.2, reject]
  rw [stopped] at collected
  exact ⟨priority reports codes collected, no_publication reports submit sync payload collected (by decide)⟩

#print axioms wide_bounds
#print axioms carry
#print axioms narrow_add
#print axioms wide_exact
#print axioms wide_add
#print axioms wide_product
#print axioms tree
#print axioms under_zero
#print axioms observed_call
#print axioms all_bounds
#print axioms padding
#print axioms skipped
#print axioms called
#print axioms priority
#print axioms no_publication
#print axioms failed_invocation

end Sator.GpuDimensions
