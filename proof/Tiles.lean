import Threading

/-! CPU tiling for a total producer whose only observer reads one
    consecutive range per block. Width and block count are checked.
    See research/kernel-tiles.md for the compiler recognition rules. -/
namespace Sator.Tiles
open Kernel

variable {ε α σ : Type}

def enabled (n blocks width : Nat) : Prop :=
  16384 ≤ n ∧ 256 ≤ width ∧ width ≤ 65536 ∧ blocks * width = n ∧ n < 2^32

def whole (produce : Nat → Word) (n : Nat) :=
  (List.range n).map produce

def tile (produce : Nat → Word) (b width : Nat) :=
  (List.range' (b*width) width).map produce

/-- The entire observable input of a block. Any additional state and
    scalar captures can be part of the consumer closure. -/
def reads (xs : List Word) (b width : Nat) :=
  (List.range width).map (fun j => xs[b*width+j]?)

theorem generated_once (produce : Nat → Word) {n blocks width : Nat}
    (ok : enabled n blocks width) :
    let indices := (List.range blocks).map (fun b => List.range' (b*width) width)
    indices.flatten = List.range n ∧ indices.flatten.Nodup ∧
    ((List.range blocks).map (fun b => tile produce b width)).flatten =
      whole produce n := by
  have partition := Threading.row_major 0 width blocks
  simp only [Nat.zero_add, ok.2.2.2.1] at partition
  rw [← List.range_eq_range'] at partition
  dsimp only
  refine ⟨partition, partition ▸ List.nodup_range, ?_⟩
  unfold whole tile
  rw [← partition, ← map_chunks, List.map_map]
  rfl

theorem fits {n blocks width b : Nat} (ok : enabled n blocks width) (live : b < blocks) :
    b*width + width ≤ n ∧ b*width < n ∧ b*width + width < 2^32 := by
  rcases ok with ⟨_, _, _, rfl, fit⟩
  have bound := Nat.mul_le_mul_right width live
  rw [Nat.succ_mul] at bound
  omega

theorem exact_word_bounds {n blocks width b : Nat} (ok : enabled n blocks width)
    (live : b < blocks) :
    let first := BitVec.ofNat 32 b * BitVec.ofNat 32 width
    first.toNat = b*width ∧ (first + BitVec.ofNat 32 width).toNat = b*width + width := by
  obtain ⟨_, _, fit⟩ := fits ok live
  dsimp only
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  simp [Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt (show b*width < 2^32 by omega)]

theorem private_read (produce : Nat → Word) (b width : Nat) :
    reads (tile produce b width) 0 width =
      (List.range width).map (fun j => some (produce (b*width+j))) := by
  apply List.map_congr_left
  intro j h
  have valid : j < width := List.mem_range.mp h
  simp [tile, valid]

theorem whole_read (produce : Nat → Word) {n blocks width b : Nat}
    (ok : enabled n blocks width) (live : b < blocks) :
    reads (whole produce n) b width =
      (List.range width).map (fun j => some (produce (b*width+j))) := by
  apply List.map_congr_left
  intro j h
  have valid := List.mem_range.mp h
  have bound := (fits ok live).1
  have hit : b*width+j < n := by omega
  simp [whole, hit]

abbrev Consumer (α : Type) := List (Option Word) → α

def eager (produce : Nat → Word) (consume : Consumer α) (n blocks width : Nat) :=
  (List.range blocks).map (fun b => consume (reads (whole produce n) b width))

def tiled (produce : Nat → Word) (consume : Consumer α) (blocks width : Nat) :=
  (List.range blocks).map (fun b => consume (reads (tile produce b width) 0 width))

theorem same_observation (produce : Nat → Word) (consume : Consumer α)
    {n blocks width b : Nat} (ok : enabled n blocks width) (live : b < blocks) :
    consume (reads (tile produce b width) 0 width) =
      consume (reads (whole produce n) b width) := by
  rw [private_read, whole_read produce ok live]

theorem same_map (produce : Nat → Word) (consume : Consumer α)
    {n blocks width : Nat} (ok : enabled n blocks width) :
    tiled produce consume blocks width = eager produce consume n blocks width := by
  apply List.map_congr_left
  exact fun _ h => same_observation produce consume ok (List.mem_range.mp h)

theorem same_error (produce : Nat → Word) (consume : Consumer (Except ε α))
    {n blocks width b : Nat} (ok : enabled n blocks width) (e : ε)
    (failed : (eager produce consume n blocks width)[b]? = some (.error e)) :
    (tiled produce consume blocks width)[b]? = some (.error e) := by
  rw [same_map produce consume ok, failed]

theorem same_sum (produce : Nat → Word) (consume : Consumer Word)
    {n blocks width : Nat} (ok : enabled n blocks width) :
    total id (tiled produce consume blocks width) =
      total id (eager produce consume n blocks width) := by
  rw [same_map produce consume ok]

theorem payload (workers width : Nat) (w : workers ≤ 256) (cap : width ≤ 65536) :
    4 * width ≤ 262144 ∧ workers * (4*width) ≤ 67108864 := by
  have size : 4*width ≤ 262144 := by omega
  exact ⟨size, Nat.mul_le_mul w size⟩

/-- A disabled check keeps the full vector, including its checked failures. -/
def dispatch (produce : Nat → Word) (consume : Consumer α)
    (n blocks width : Nat) : List α :=
  if 16384 ≤ n ∧ 256 ≤ width ∧ width ≤ 65536 ∧ blocks*width = n ∧ n < 2^32
    then tiled produce consume blocks width
    else eager produce consume n blocks width

theorem guarded (produce : Nat → Word) (consume : Consumer α) (n blocks width : Nat) :
    dispatch produce consume n blocks width = eager produce consume n blocks width := by
  unfold dispatch
  split
  · exact same_map produce consume ‹_›
  · rfl

/-- Counts and producer captures evaluate once before dispatch.
    Further arguments are effect-free scalar copies in the accepted shape. -/
theorem captures (eval : σ → Except ε (Nat × (Nat → Word)) × σ)
    (consume : Consumer α) (s : σ) (blocks width : Nat) :
    let (c, s') := eval s
    (c.map (fun a => dispatch a.2 consume a.1 blocks width), s') =
    (c.map (fun a => eager a.2 consume a.1 blocks width), s') := by
  simp only [guarded]

#print axioms generated_once
#print axioms fits
#print axioms exact_word_bounds
#print axioms private_read
#print axioms whole_read
#print axioms same_observation
#print axioms same_map
#print axioms same_error
#print axioms same_sum
#print axioms payload
#print axioms guarded
#print axioms captures

end Sator.Tiles
