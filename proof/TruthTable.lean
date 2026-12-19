import Laws

/-! A finite input domain for a closed scalar law. Both the original and
    optimized schedules have to agree with their respective row evaluators
    on arbitrary raw ABI inputs. All table reductions take place in Lean. -/
namespace Sator.TruthTable
open Core Laws

/-- The representative of any raw word belongs to the finite interval
    [0, mask]. The mask may cover more bits than a particular read. -/
def project (mask : W) (x : W) : Fin (mask.toNat + 1) :=
  ⟨(x &&& mask).toNat, by
    rw [BitVec.toNat_and]
    exact Nat.lt_succ_of_le Nat.and_le_right⟩

def word (x : Nat) : W := BitVec.ofNat 32 x

theorem projected (mask x : W) : word (project mask x).val = x &&& mask := by
  simp [word, project]

theorem read (mask m x : W) (covers : mask &&& m = m) :
    word (project mask x).val &&& m = x &&& m := by
  rw [projected, BitVec.and_assoc, covers]

theorem read_left (mask m x : W) (covers : mask &&& m = m) :
    m &&& word (project mask x).val = m &&& x := by
  rw [BitVec.and_comm m _, read mask m x covers, BitVec.and_comm]

theorem bool (x : W) (valid : x = 0 ∨ x = 1) :
    word (project 1 x).val = x := by
  rw [projected]
  rcases valid with rfl | rfl <;> decide

/-- Resolve the register index before evaluating any data-dependent gate.
    The circuit link uses this rule on the raw environment, including
    arbitrary words outside the Boolean input domain. -/
theorem read_put (input : Env) (dst : Nat) (value : W) (i : Nat) :
    put input dst value i = cond (i == dst) value (input i) := by
  by_cases h : i = dst <;> simp [put, h]

/-- Enumerate only the data of the indices. Coverage follows by induction,
    without evaluating dependent proofs in each row. -/
def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every p n && p n

theorem complete {p : Nat → Bool} {n : Nat} (ok : every p n) (i : Fin n) : p i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [every, Bool.and_eq_true] at ok
    by_cases last : i.val = n
    · exact last.symm ▸ ok.2
    · exact ih ok.1 ⟨i.val, by omega⟩

/-- Check a closed, call-free body against the actual scalar input types. -/
def typed (inputs : List Ty) (b : Body) : Bool :=
  b.arity == inputs.length &&
    match check (fun _ => none) b.code b.arity (fun i => inputs[i]?) with
    | none => false
    | some Δ => Δ b.output == some .bit

theorem output_well {inputs : List Ty} {b : Body} {ρ : Env} (ok : typed inputs b)
    (m : Models (fun i => inputs[i]?) ρ) : Well .bit (result b ρ) := by
  simp only [typed, Bool.and_eq_true] at ok
  have h := ok.2
  cases eq : check (fun _ => none) b.code b.arity (fun i => inputs[i]?) with
  | none => simp [eq] at h
  | some Δ =>
    have ret : Δ b.output = some .bit := by simpa [eq] using h
    exact valid_output (by intro f ts t vs ht; contradiction) b.code m eq ret

def row (x y : W) : Bool := x == 1 && y == 1

/-- Scalar methods may return arbitrary words. The backend's existing
    type and frame checks remain separate obligations. -/
def same (x y : W) : Bool := x == y

theorem equal {a b : Body} {ρ : Env} {x y : W}
    (source : result a ρ = x) (target : result b ρ = y) (tested : same x y) :
    result a ρ = result b ρ := by
  exact source.trans ((beq_iff_eq.mp tested).trans target.symm)

/-- Specialize the projected row proof only after checking the source and
    the fused body against the original input signature. -/
theorem transfer {inputs : List Ty} {a b : Body} {ρ : Env} {x y : W}
    (_source : typed inputs a) (_target : typed inputs b)
    (source : result a ρ = x) (target : result b ρ = y) (tested : row x y) :
    result a ρ = 1 ∧ result a ρ = result b ρ := by
  simp only [row, Bool.and_eq_true, beq_iff_eq] at tested
  exact ⟨source.trans tested.1, (source.trans tested.1).trans (target.trans tested.2).symm⟩

#print axioms projected
#print axioms read
#print axioms read_left
#print axioms bool
#print axioms read_put
#print axioms complete
#print axioms output_well
#print axioms equal
#print axioms transfer
end Sator.TruthTable
