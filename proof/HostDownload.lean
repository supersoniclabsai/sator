import Std

/-! A fresh host vector receives an entire map in a single contiguous slice.
Unsigned index wrapping is part of the baseline loop. -/
namespace Sator.HostDownload

abbrev Word := BitVec 32
abbrev Words := Nat → Word
abbrev Capacity : Nat := 2^32

def fits (length base n : Nat) := base ≤ length ∧ n ≤ length - base

theorem interval {size base n : Nat} :
    fits size base n ↔ base + n ≤ size := by unfold fits; omega

theorem all_indices {size base n i : Nat} (legal : fits size base n)
    (host : size < Capacity) (live : i < n) :
    (base + i) % Capacity = base + i ∧ base + i < size := by
  rw [interval] at legal
  exact ⟨Nat.mod_eq_of_lt (by omega), by omega⟩

theorem byte_range {size base n : Nat} (legal : fits size base n)
    (host : size < Capacity) :
    4*base + 4*n ≤ 4*size ∧ 4*size < 2^64 ∧ 4*n < 2^64 := by
  rw [interval] at legal
  unfold Capacity at host
  omega

theorem smaller_peak (size n : Nat) : 4*size ≤ 4*n + 4*size := by omega

def put (m : Words) (k : Nat) (v : Word) : Words :=
  fun j => if k = j then v else m j

/-- The source loop executes lower iterations first, preserving the first error. -/
def copy (size base : Nat) (source initial : Words) : Nat → Option Words
  | 0 => some initial
  | n+1 => do
    let prior ← copy size base source initial n
    let k := (base+n) % Capacity
    if k < size then some (put prior k (source n)) else none

def splice (base n : Nat) (source initial : Words) : Words :=
  fun j => if base ≤ j ∧ j-base < n then source (j-base) else initial j

theorem at_source (base n : Nat) (source initial : Words) {i : Nat} (live : i < n) :
    splice base n source initial (base+i) = source i := by simp [splice,live]

theorem exterior (base n : Nat) (source initial : Words) {j : Nat}
    (outside : j < base ∨ base+n ≤ j) :
    splice base n source initial j = initial j := by
  unfold splice
  split
  · omega
  · rfl

theorem extend (base n : Nat) (source initial : Words) :
    put (splice base n source initial) (base+n) (source n) =
      splice base (n+1) source initial := by
  funext j
  by_cases last : base+n = j
  · subst j
    simp [put,splice]
  · have same : base ≤ j ∧ j-base < n+1 ↔ base ≤ j ∧ j-base < n := by omega
    simp [put,splice,last,same]

theorem copy_is_splice {size base n : Nat} (host : size < Capacity)
    (legal : fits size base n) (source initial : Words) :
    copy size base source initial n = some (splice base n source initial) := by
  induction n with
  | zero =>
    have empty : splice base 0 source initial = initial := by funext j; simp [splice]
    rw [empty,copy]
  | succ n ih =>
    have h := all_indices legal host (Nat.lt_succ_self n)
    have less : fits size base n := by unfold fits at *; omega
    simp [copy,ih less,h.1,h.2,extend]

instance (size base n : Nat) : Decidable (fits size base n) :=
  inferInstanceAs (Decidable (base ≤ size ∧ n ≤ size - base))

def plan (size base n : Nat) (source initial : Words) (directAllocation : Bool) :=
  if n = 0 then some initial
  else if directAllocation = true ∧ fits size base n then some (splice base n source initial)
  else copy size base source initial n

theorem equivalent {size : Nat} (host : size < Capacity)
    (base n : Nat) (source initial : Words) (directAllocation : Bool) :
    plan size base n source initial directAllocation = copy size base source initial n := by
  unfold plan
  split
  · subst n
    rfl
  · split
    · rename_i ok
      exact (copy_is_splice host ok.2 source initial).symm
    · rfl

theorem empty (size base : Nat) (source initial : Words) (a : Bool) :
    plan size base 0 source initial a = some initial := by simp [plan]

theorem no_skip_invalid {size base n : Nat} (bad : ¬ fits size base (n+1))
    (source initial : Words) (a : Bool) :
    plan size base (n+1) source initial a = copy size base source initial (n+1) := by
  simp [plan,bad]

theorem overflowing_index {size base n : Nat} (host : size < Capacity)
    (wrap : Capacity ≤ base+n) : ¬ fits size base n := by
  rw [interval]
  omega

inductive Event where
  | worker | status | transfer | release | publish
  deriving DecidableEq

def actions (n : Nat) (workerOK transferOK releaseOK : Bool) : List Event :=
  if n = 0 then [.publish]
  else [.worker,.status] ++ (if workerOK then [.transfer] else []) ++ [.release] ++
    if workerOK && transferOK && releaseOK then [.publish] else []

theorem zero_dispatch (a b c : Bool) : actions 0 a b c = [.publish] := rfl

theorem no_failed_transfer (n : Nat) (b c : Bool) :
    actions (n+1) false b c = [.worker,.status,.release] := by simp [actions]

theorem publish_after_cleanup (n : Nat) (a b c : Bool) :
    Event.publish ∈ actions (n+1) a b c ↔ a = true ∧ b = true ∧ c = true := by
  cases a <;> cases b <;> cases c <;> simp [actions]

theorem single_download (n : Nat) (b c : Bool) :
    (actions (n+1) true b c).count .transfer = 1 := by
  cases b <;> cases c <;> simp [actions]

#print axioms interval
#print axioms all_indices
#print axioms byte_range
#print axioms smaller_peak
#print axioms at_source
#print axioms exterior
#print axioms extend
#print axioms copy_is_splice
#print axioms equivalent
#print axioms empty
#print axioms no_skip_invalid
#print axioms overflowing_index
#print axioms zero_dispatch
#print axioms no_failed_transfer
#print axioms publish_after_cleanup
#print axioms single_download
end Sator.HostDownload
