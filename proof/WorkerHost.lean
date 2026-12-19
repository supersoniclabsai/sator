import DeviceFlow
import GpuImage

/-! Checked dispatch into a single preassembled worker module. -/
namespace Sator.WorkerHost
open Sator.Kernel Sator.Kernel.Cuda Sator.GpuImage

theorem trusted_image {asm : Nat → File → Option File} {gpu : Nat} {ptx : File} {im : Image}
    (source : request asm gpu ptx = some im) (arch : 70 ≤ gpu) (size : im.bytes.length ≤ 2^25) :
    im.source = ptx ∧ im.gpu = gpu ∧ asm gpu ptx = some im.bytes ∧
    70 ≤ im.gpu ∧ 64 ≤ im.bytes.length ∧ im.bytes.length ≤ 2^25 ∧
    architecture im.bytes = some gpu := by
  obtain ⟨src, sm, result, ok⟩ := associated asm source
  obtain ⟨lo, _, _, target⟩ := checked ok
  exact ⟨src, sm, result, by omega, lo, size, target⟩

inductive Arg where
  | word (bits : Word)
  | ptr (value : BitVec 64)
  deriving DecidableEq

abbrev Pointer := BitVec 64

def view (base : Pointer) (count width : Word) (planes : Bool) :=
  [Arg.ptr base, .word count, .word width, .word (if planes then 1 else 0)]

def pass (n : Word) (dest flags : Pointer) (captures : List (List Arg)) (pools : List Pointer) :=
  [Arg.word n, .ptr dest, .ptr flags] ++ captures.flatten ++ pools.map Arg.ptr

theorem captured (n : Word) (dest flags : Pointer)
    (before after : List (List Arg)) (args : List Arg) (pools : List Pointer) :
    ((pass n dest flags (before ++ args :: after) pools).drop (3 + before.flatten.length)).take
      args.length = args := by
  unfold pass
  rw [List.flatten_append, List.flatten_cons]
  rw [← List.append_assoc, List.append_assoc]
  let head := [Arg.word n, .ptr dest, .ptr flags] ++ before.flatten
  have length : 3 + before.flatten.length = head.length := by simp [head]; omega
  rw [length]
  change ((head ++ _).drop head.length).take args.length = args
  simp [List.append_assoc]

theorem array_abi (n : Word) (dest flags base : Pointer) (count width : Word) (planes : Bool)
    (before after : List (List Arg)) (pools : List Pointer) :
    ((pass n dest flags (before ++ view base count width planes :: after) pools).drop
      (3 + before.flatten.length)).take 4 =
    [Arg.ptr base, .word count, .word width, .word (if planes then 1 else 0)] :=
  captured n dest flags before after (view base count width planes) pools

theorem tuple_abi (left right : List Word) :
    (left ++ right).map Arg.word = left.map Arg.word ++ right.map Arg.word := by
  rw [List.map_append]

def slot (planes : Bool) (n w i f : Nat) :=
  if planes then address n f i else address w i f

def atSlot (planes : Bool) (n w : Nat) (rows : Nat → Nat → Word) (p : Nat) :=
  if planes then rows (p%n) (p/n) else rows (p/w) (p%w)

theorem same_cells (planes : Bool) (rows : Nat → Nat → Word) {n w i f : Nat}
    (hi : i < n) (hf : f < w) :
    atSlot planes n w rows (slot planes n w i f) = rows i f := by
  cases planes
  · simp [slot, atSlot, (field_lane (f := i) hf).1, (field_lane (f := i) hf).2]
  · simp [slot, atSlot, (field_lane (f := f) hi).1, (field_lane (f := f) hi).2]

theorem distinct (planes : Bool) {n w i j f g : Nat} (hi : i < n) (hj : j < n)
    (hf : f < w) (hg : g < w) (same : slot planes n w i f = slot planes n w j g) :
    i = j ∧ f = g := by
  cases planes
  · exact one_writer hf hg same
  · exact (one_writer hi hj same).symm

theorem safe_byte (planes : Bool) {n w i f : Nat} (hi : i < n) (hf : f < w)
    (fit : n*w ≤ (2^64 - 1)/4) :
    slot planes n w i f < n*w ∧ slot planes n w i f*4+3 < 2^64 := by
  have h : slot planes n w i f < n*w := by
    cases planes
    · apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right w hi)
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left hf _
    · rw [Nat.mul_comm n w]
      apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right n hf)
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left hi _
  exact ⟨h, by omega⟩

theorem flat {n i : Nat} (p : Bool) : slot p n 1 i 0 = i := by
  cases p <;> simp [slot, address]

theorem packed_borrow (held : Nat → Bool)
    (steps : List (DeviceFlow.State → Option DeviceFlow.State)) (state : DeviceFlow.State) :
    DeviceFlow.stepAll (steps.map (DeviceFlow.onDevice held)) (DeviceFlow.encode held state) =
      DeviceFlow.stepAll steps state := DeviceFlow.iterations held steps state

theorem workspace {n size position i : Nat} (within : i < n) (live : position < size)
    (budget : size*n ≤ 2^28) :
    (i*size + position)*4 + 3 < 2^30 := by
  have h : i*size+position < n*size := by
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right size within)
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left live _
  rw [Nat.mul_comm n size] at h
  omega

theorem dimensions {n : Nat} (size : n < 2^32) :
    n + 127 < 2^64 ∧ blocks n 128 < 2^31 ∧ (blocks n 128 = 0 ↔ n = 0) := by
  obtain ⟨a,b,c⟩ := grid n 128 size (Or.inl rfl)
  exact ⟨by omega,b,c⟩

theorem observes_all (results : List Nat) :
    (results.filter (· != 0)).foldl max 0 = 0 ↔ ∀ code ∈ results, code = 0 := by
  rw [atomic_nonzero, max_zero]
  simp

def sum (values: List Word) (device : Word) :=
  if values.length < 4096 then total id values else device

theorem reduction (values : List Word) (groups : List (List Word)) (padding : Nat)
    (complete : groups.flatten = values ++ List.replicate padding 0)
    (published : List Word) (order : published.Perm (groups.map (total id))) :
    sum values (total id published) = total id values := by
  unfold sum
  rw [DeviceFlow.atomic_result _ _ order, complete, DeviceFlow.padding, ite_self]

inductive Resource where
  | primary | pushed | loaded
  deriving DecidableEq

def acquisitions : List Resource := [.primary, .pushed, .loaded]

def release (count : Nat) := (acquisitions.take count).reverse

theorem reverse_cleanup (count : Nat) :
    release count = if count = 0 then [] else if count = 1 then [.primary]
      else if count = 2 then [.pushed, .primary] else [.loaded, .pushed, .primary] := by
  match count with
  | 0 | 1 | 2 => rfl
  | _+3 => simp [release, acquisitions]

def openCount (requests : List Nat) :=
  if requests.any (· != 0) then 1 else 0

theorem lazy_open (requests : List Nat) :
    openCount requests ≤ 1 ∧ (openCount requests = 0 ↔ ∀ n ∈ requests, n = 0) := by
  simp [openCount]
  split <;> decide

/-- Successful publication requires a transfer, all worker statuses and
    every release. The driver may fail while unwinding an earlier error. -/
def output (candidate : Option Word) (completed : Bool) (errors : List Nat)
    (cleanup : List Bool) : Option Word :=
  if completed && (errors.filter (· != 0)).foldl max 0 == 0 && cleanup.all id
    then candidate else none

theorem publication (candidate : Option Word) (completed : Bool) (errors : List Nat)
    (cleanup : List Bool) (value : Word) :
    output candidate completed errors cleanup = some value ↔
    completed = true ∧ (∀ code ∈ errors, code = 0) ∧
      (∀ ok ∈ cleanup, ok = true) ∧ candidate = some value := by
  simp [output, observes_all, and_assoc]

theorem no_stdout (candidate : Option Word) (completed : Bool) (errors : List Nat)
    (cleanup : List Bool) (bad : candidate = none ∨ completed = false ∨
        (∃ code ∈ errors, code ≠ 0) ∨ false ∈ cleanup) :
    output candidate completed errors cleanup = none := by
  cases h : output candidate completed errors cleanup with
  | none => rfl
  | some value =>
    obtain ⟨ok, zero, released, returned⟩ := (publication _ _ _ _ _).mp h
    rcases bad with bad|bad|⟨code, member, bad⟩|bad
    · exact returned.symm.trans bad
    · simp [ok] at bad
    · exact False.elim (bad (zero code member))
    · have := released false bad
      contradiction

#print axioms trusted_image
#print axioms array_abi
#print axioms tuple_abi
#print axioms same_cells
#print axioms distinct
#print axioms safe_byte
#print axioms flat
#print axioms packed_borrow
#print axioms workspace
#print axioms dimensions
#print axioms observes_all
#print axioms reduction
#print axioms reverse_cleanup
#print axioms lazy_open
#print axioms publication
#print axioms no_stdout
end Sator.WorkerHost
