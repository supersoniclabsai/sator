import GpuImage

/-! Trusted device images, bounded driver storage, and synchronous host output. -/
namespace Sator.TensorDriver
open Sator.GpuImage

/-- The CLI supplies a trusted assembler result for exactly this PTX file. -/
theorem embedded {asm : Nat → File → Option File} {gpu : Nat} {ptx : File} {im : Image}
    (linked : request asm gpu ptx = some im) (supported : 70 ≤ im.gpu)
    (fits : im.bytes.length ≤ 2^25) :
    im.source = ptx ∧ asm gpu ptx = some im.bytes ∧
    64 ≤ im.bytes.length ∧ im.bytes.length ≤ 2^25 ∧
    im.bytes.take 7 = [127,69,76,70,2,1,1] ∧ (im.bytes.drop 16).take 4 = [2,0,190,0] ∧
    architecture im.bytes = some gpu ∧ 70 ≤ gpu := by
  obtain ⟨src, sm, output, ok⟩ := associated asm linked
  obtain ⟨lo, magic, kind, arch⟩ := checked ok
  exact ⟨src, output, lo, fits, magic, kind, arch, sm ▸ supported⟩

def pad (n : Nat) := (n+127)/128*128
def footprint (ns : List Nat) := (ns.map pad).sum

theorem padding (n : Nat) : n ≤ pad n ∧ pad n < n+128 ∧ pad n%128 = 0 := by
  unfold pad
  omega

theorem aligned (ns : List Nat) : footprint ns % 128 = 0 := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change (pad n + footprint ns)%128 = 0
    have h := (padding n).2.2
    omega

theorem no_overlap (before mid : List Nat) {n x : Nat} (inside : x < n) (y : Nat) :
    footprint before + x < footprint (before ++ n::mid) + y := by
  have := (padding n).1
  simp only [footprint, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

theorem fits {ns : List Nat} (sizes : ∀ n ∈ ns, n ≤ 2^26) :
    footprint ns ≤ ns.length * 2^26 := by
  induction ns with
  | nil => simp [footprint]
  | cons n ns ih =>
    have head := sizes n (by simp)
    have tail := ih (fun m hm => sizes m (List.mem_cons_of_mem _ hm))
    change pad n + footprint ns ≤ (ns.length+1)*2^26
    unfold pad
    omega

/-- Inputs and result have at most 2^24 words each. The optional workspace
    has at most 2^26 words. Sizes and offsets here are measured in bytes. -/
theorem allocation {ns : List Nat} (sizes : ∀ n ∈ ns, n ≤ 2^26)
    (arity : ns.length ≤ 512) {scratch : Nat} (workspace : scratch ≤ 2^28) :
    footprint ns + pad scratch < 2^36 := by
  have total := fits sizes
  have extra := padding scratch
  omega

theorem device_pointer {base bytes offset n i : Nat} (address : base + bytes < 2^64)
    (region : offset+n ≤ bytes) (inside : i < n) :
    base ≤ base + offset + i ∧ base + offset + i < 2^64 := by omega

def capacity (inputs : List Nat) (output : Nat) := min (max inputs.sum output) (2^26)
def start (cap used n : Nat) := if n > cap-used then 0 else used

theorem bounded_pin {inputs : List Nat} {output : Nat}
    (within : ∀ n ∈ inputs, n ≤ 2^26) (ok : output ≤ 2^26) :
    output ≤ capacity inputs output ∧ capacity inputs output ≤ 2^26 ∧
    ∀ n ∈ inputs, n ≤ capacity inputs output := by
  unfold capacity
  refine ⟨by omega, by omega, ?_⟩
  intro n h
  have bound := within n h
  obtain ⟨l, r, rfl⟩ := List.append_of_mem h
  simp only [List.sum_append, List.sum_cons]
  omega

/-- For each upload, either all preceding uploads finished before overwriting
    the staging area or the live prefix is disjoint from the new bytes. -/
theorem pin_reuse {cap used n : Nat} (prev : used ≤ cap) (fits : n ≤ cap)
    (drained : Bool) (sync : n > cap-used → drained = true) :
    start cap used n + n ≤ cap ∧
    ∀ i j, i < used → j < n → drained = true ∨ i < start cap used n + j := by
  unfold start
  split
  · rename_i h
    exact ⟨by omega, fun _ _ _ _ => Or.inl (sync h)⟩
  · exact ⟨by omega, fun _ _ _ _ => Or.inr (by omega)⟩

inductive Resource where
  | primary | pushed | stream | loaded | pinned | arena
  deriving DecidableEq

def obtainOrder : List Resource := [.primary, .pushed, .stream, .loaded, .pinned, .arena]

/-- Each true cleanup flag denotes success. Failed cleanup is sticky and
    cannot skip later attempts. -/
def unwind (drop : Resource → Bool) : List Resource → List Resource × Bool
  | [] => ([], true)
  | r::rs =>
    let more := unwind drop rs
    (r::more.1, drop r && more.2)

theorem attempts (drop : Resource → Bool) (live : List Resource) :
    (unwind drop live).1 = live ∧
    ((unwind drop live).2 = true ↔ ∀ r ∈ live, drop r = true) := by
  induction live with
  | nil => simp [unwind]
  | cons r rs ih => simp [unwind, ih.1, ih.2]

theorem release_order (drop : Resource → Bool) (acquired : Nat) :
    let held := obtainOrder.take acquired
    (unwind drop held.reverse).1 = held.reverse ∧
      ((unwind drop held.reverse).2 = true ↔ ∀ r ∈ held, drop r = true) := by
  simpa only [List.mem_reverse] using attempts drop (obtainOrder.take acquired).reverse

theorem balanced (held : Nat) (push : 2 ≤ held) :
    (obtainOrder.take held).reverse =
      ([Resource.stream, .loaded, .pinned, .arena].take (held-2)).reverse ++ [.pushed,.primary] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le push
  rw [Nat.add_comm, Nat.add_sub_cancel]
  simp [obtainOrder, List.take]

/-- A candidate is transferred into host-private storage. Commit only when
    the ordered stream, the private transfer and every cleanup all succeed. -/
def commit (old : α) (candidate : Option α) (sync copied : Bool)
    (drop : Resource → Bool) (held : Nat) : α :=
  publish old candidate (sync && copied && (unwind drop (obtainOrder.take held).reverse).2)

theorem unchanged (old : α) (candidate : Option α) (sync copied : Bool)
    (drop : Resource → Bool) (held : Nat)
    (failed : candidate = none ∨ sync = false ∨ copied = false ∨
      ∃ r ∈ obtainOrder.take held, drop r = false) :
    commit old candidate sync copied drop held = old := by
  apply atomic
  rcases failed with bad|bad|bad|⟨r,live,bad⟩
  · exact Or.inl bad
  · simp [bad]
  · simp [bad]
  · right
    have cleanup := (release_order drop held).2
    have no : (unwind drop (obtainOrder.take held).reverse).2 = false := by
      apply Bool.eq_false_iff.mpr
      intro ok
      have := cleanup.mp ok r live
      simp [bad] at this
    simp [no]

theorem failed_stage (old initial : α) (before after : List (α → Option α))
    (bad : α → Option α) (gone : ∀ x, bad x = none)
    (sync copied : Bool) (drop : Resource → Bool) (held : Nat) :
    commit old (schedule (before ++ bad::after) initial) sync copied drop held = old :=
  unchanged _ _ _ _ _ _ (Or.inl (abort before after bad initial gone))

theorem committed (old result : α) (drop : Resource → Bool) (held : Nat)
    (ok : ∀ r ∈ obtainOrder.take held, drop r = true) :
    commit old (some result) true true drop held = result := by
  have success := (release_order drop held).2.mpr ok
  simp [commit, success, publish]

#print axioms embedded
#print axioms padding
#print axioms aligned
#print axioms no_overlap
#print axioms allocation
#print axioms device_pointer
#print axioms bounded_pin
#print axioms pin_reuse
#print axioms release_order
#print axioms balanced
#print axioms unchanged
#print axioms failed_stage
#print axioms committed

end Sator.TensorDriver
