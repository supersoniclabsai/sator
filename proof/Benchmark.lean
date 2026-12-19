import Kernel

/-! The reference checker visits each distinct row once, then reuses that
    sum for whole repeated periods. The compiled programs visit every row.
    Row values include any weight and can be arbitrary natural numbers. -/
namespace Sator.Benchmark

def prefixSum (f : Nat → Nat) (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixSum f p n + f (n % p)

theorem append (f : Nat → Nat) (p k n : Nat) :
    prefixSum f p (k*p+n) = prefixSum f p (k*p) + prefixSum f p n := by
  induction n with
  | zero => rw [Nat.add_zero, prefixSum, Nat.add_zero]
  | succ n ih =>
    have idx : (k*p+n) % p = n % p := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    change prefixSum f p (k*p+n) + f ((k*p+n) % p) =
      prefixSum f p (k*p) + (prefixSum f p n + f (n % p))
    rw [ih, idx, Nat.add_assoc]

theorem whole (f : Nat → Nat) (p k : Nat) :
    prefixSum f p (k*p) = k * prefixSum f p p := by
  induction k with
  | zero => rw [Nat.zero_mul, prefixSum, Nat.zero_mul]
  | succ k ih => rw [Nat.succ_mul, append, ih, Nat.succ_mul]

theorem fold (f : Nat → Nat) (p n : Nat) :
    Kernel.total (fun i => BitVec.ofNat 32 (f (i % p))) (List.range n) =
      BitVec.ofNat 32 (prefixSum f p n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixSum, BitVec.ofNat_add, ← ih, List.range_succ]
    simp only [Kernel.total, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem reference (f : Nat → Nat) (groups : Nat) :
    Kernel.total (fun i => BitVec.ofNat 32 (f (i % 65536))) (List.range (groups * 64)) =
      BitVec.ofNat 32 ((groups / 1024) * prefixSum f 65536 65536 +
        prefixSum f 65536 (groups % 1024 * 64)) := by
  have size : groups * 64 = groups / 1024 * 65536 + groups % 1024 * 64 := by omega
  rw [fold, size, append, whole]

theorem index (group lane : Nat) :
    ((group * 64 + lane) % 2^32) % 65536 = (group * 64 + lane) % 65536 :=
  Nat.mod_mod_of_dvd _ (by decide)

#print axioms reference
#print axioms index
end Sator.Benchmark
