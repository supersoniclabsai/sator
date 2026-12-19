import DeviceFlow

/-! ABI, address, control and observation rules for parallel assembly. -/
namespace Sator.WorkerPtx
open Kernel Kernel.Cuda

def active (b t n : Nat) : Option (BitVec 32) :=
  let i := b * 128 + t
  if i < n then some (BitVec.ofNat 32 i) else none

theorem index_exact {b t n : Nat} (h : b * 128 + t < n) (hn : n < 2^32) :
    (active b t n).map BitVec.toNat = some (b * 128 + t) := by
  simp [active,h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans h hn)]

theorem no_padding {b t n : Nat} (h : n ≤ b * 128 + t) :
    active b t n = none := by simp [active,Nat.not_lt_of_le h]

def addr (planes : Bool) (n w i f : Nat) :=
  i * (if planes then 1 else w) + f * (if planes then n else 1)

theorem layout (planes : Bool) {n w i f : Nat} (hi : i < n) (hf : f < w) :
    addr planes n w i f < n * w := by
  cases planes
  · simp [addr]
    exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega : i*w+f < (i+1)*w)
      (Nat.mul_le_mul_right w hi)
  · simp [addr]
    rw [Nat.mul_comm n w, Nat.add_comm]
    exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega : f*n+i < (f+1)*n)
      (Nat.mul_le_mul_right n hf)

theorem address_bytes (planes : Bool) {n w i f : Nat} (hi : i < n) (hf : f < w)
    (size : 4 * (n*w) < 2^64) :
    4 * addr planes n w i f + 3 < 2^64 := by
  have q := layout planes hi hf
  omega

theorem distinguish (planes : Bool) {n w i j f g : Nat}
    (hi : i < n) (hj : j < n) (hf : f < w) (hg : g < w)
    (eq : addr planes n w i f = addr planes n w j g) : i = j ∧ f = g := by
  cases planes
  · apply one_writer hf hg
    simpa [addr,address] using eq
  · have q : address n f i = address n g j := by
      simpa [address,addr,Nat.add_comm] using eq
    exact (one_writer hi hj q).symm

def view (planes : Bool) (n w : Nat) (backing : Nat → Word) (i f : Nat) :=
  if i < n then if f < w then some (backing (addr planes n w i f)) else none else none

theorem borrowed {n w : Nat} (left right : Nat → Word)
    (same : ∀ i < n, ∀ f < w, left (i * w + f) = right (f * n + i)) (i f : Nat) :
    view false n w left i f = view true n w right i f := by
  by_cases a : i < n
  · by_cases b : f < w
    · simpa [view,addr,a,b,Nat.add_comm] using same i a f b
    · simp [view,a,b]
  · simp [view,a]

theorem guards (p : Bool) (n w i f : Nat) (v : Nat → Word) :
    view p n w v i f = none ↔ n ≤ i ∨ w ≤ f := by
  unfold view
  split <;> simp_all <;> omega

theorem stride (planes : Bool) (n w i f : Nat) :
    4 * addr planes n w i f =
      i * (4 * (if planes then 1 else w)) + f * (4 * (if planes then n else 1)) := by
  rw [addr, Nat.mul_add, Nat.mul_left_comm 4 i, Nat.mul_left_comm 4 f]

def assign (old : Nat → Word) (rhs : Nat → Word) (base len : Nat) : Nat → Word :=
  fun j => if base ≤ j ∧ j - base < len then rhs (j - base) else old j

theorem snapshot (old : Nat → Word) (source : Nat → Nat)
    {base len k : Nat} (h : k < len) :
    assign old (old ∘ source) base len (base + k) = old (source k) := by
  simp [assign,h]

theorem other_register (old rhs : Nat → Word) {base len j : Nat}
    (h : j < base ∨ base + len ≤ j) : assign old rhs base len j = old j := by
  unfold assign
  split <;> first | rfl | omega

def guard (safe : Bool) (thenDo : Unit → Option α) := if safe then thenDo () else none

theorem failed (next : Unit → Option α) (later : α → Option β) :
    (guard false next).bind later = none := rfl

theorem successful (next : Unit → Option α) : guard true next = next () := rfl

theorem checked_div (x y : Word) :
    guard (y != 0) (fun _ => some (x / y)) =
      if y = 0 then none else some (x / y) := by
  by_cases h : y = 0 <;> simp [guard,h]

theorem shift_mask (k : Word) :
    (k &&& 31).toNat = k.toNat % 32 := by
  rw [BitVec.toNat_and, show (31 : Word).toNat = 2^5 - 1 by decide]
  exact Nat.and_two_pow_sub_one_eq_mod ..

theorem fused_integer (x y z : Word) :
    x * y + z = z + x * y := BitVec.add_comm _ _

theorem next_counter {i limit : Nat} (h : i < limit) (fit : limit < 2^32) :
    (BitVec.ofNat 32 (i+1)).toNat = i+1 ∧ i+1 ≤ limit := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def ordered (prefer : Bool) (x y : Word) : Word :=
  if nanBits x then y else if nanBits y then x else if prefer then x else y

theorem strict_extreme (flag : Bool) (x y : Word) :
    ordered flag x y = extreme flag x y := by
  unfold ordered extreme
  cases a : nanBits x <;> cases b : nanBits y <;> cases flag <;> simp_all

theorem canonical_idempotent (x : Word) : observe (observe x) = observe x := by
  unfold observe
  by_cases h : nanBits x
  · simp [h]
  · simp [h]

theorem status_stops {α : Type} (submit sync : Bool) (payload : α)
    (reports : List Bool) (failure : false ∈ reports) :
    publish submit sync reports payload = none := by
  simp [publish, List.all_eq_true, failure]

#print axioms index_exact
#print axioms no_padding
#print axioms layout
#print axioms address_bytes
#print axioms distinguish
#print axioms borrowed
#print axioms guards
#print axioms stride
#print axioms snapshot
#print axioms other_register
#print axioms failed
#print axioms checked_div
#print axioms shift_mask
#print axioms fused_integer
#print axioms next_counter
#print axioms strict_extreme
#print axioms canonical_idempotent
#print axioms status_stops
end Sator.WorkerPtx
