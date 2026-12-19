import Core

/-! Single-dimensional batched scalar kernels. One invocation owns one output
    element and reads one column of the parameter-major input matrix. -/
namespace Sator.Batch
open Core

theorem lane_unique {b b' t t' width : Nat} (h : t < width) (h' : t' < width)
    (same : b*width+t = b'*width+t') : b = b' ∧ t = t' := by
  have less : ∀ i j, i < j → i * width + width ≤ j * width := by
    intro i j lt
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right width lt
  have eq : b = b' := by
    rcases Nat.lt_trichotomy b b' with l | e | g
    · have := less b b' l; omega
    · exact e
    · have := less b' b g; omega
  subst b'
  exact ⟨rfl, Nat.add_left_cancel same⟩

theorem lane_covered (x w : Nat) (hw : 0 < w) :
    ∃ b t, t < w ∧ b*w+t = x := by
  refine ⟨x/w, x%w, Nat.mod_lt x hw, ?_⟩
  rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

theorem soa_bound {row lane count arity : Nat} (i : row < arity) (j : lane < count)
    (checked : 4 * (arity*count) < 2^64) :
    4 * (row*count + lane) + 3 < 4 * (arity*count) ∧ 4 * (row*count + lane) + 3 < 2^64 := by
  have bound : (row+1) * count ≤ arity * count := Nat.mul_le_mul_right count i
  rw [Nat.succ_mul] at bound
  omega

def column (data : Nat → W) (count lane : Nat) : Env := fun i => data (i*count + lane)

def launch (code : List Inst) (n result count : Nat) (data : Nat → W) (old : Nat → W)
    (lane : Nat) : W :=
  if lane < count then execute (fun _ _ => 0) code n (column data count lane) result
  else old lane

theorem active (code : List Inst) (n result count lane : Nat) (data old : Nat → W)
    (h : lane < count) :
    launch code n result count data old lane =
      execute (fun _ _ => 0) code n (fun i => data (i*count+lane)) result := by
  rw [launch, ite_eq_left h]
  rfl

theorem masked (code : List Inst) (n result count lane : Nat) (data old : Nat → W)
    (h : count ≤ lane) : launch code n result count data old lane = old lane := by
  simp [launch, Nat.not_lt.mpr h]

#print axioms lane_unique
#print axioms lane_covered
#print axioms soa_bound
#print axioms masked
end Sator.Batch
