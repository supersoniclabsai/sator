import Tensor64

/-! Standalone tensor boundary. The raw reader works in bytes. The device
    contract supplies observable words. A successful request authorizes a
    write to stdout, which can itself still fail in the operating system. -/

namespace Sator.TensorProgram
open Tensor TensorDriver

abbrev Byte := Fin 256

/-- Consume the declared slices in order. Require EOF after the last slice. -/
def frame : List Nat → List Byte → Option (List (List Byte))
  | [], raw => if raw.isEmpty then some [] else none
  | n :: ns, raw =>
    if n ≤ raw.length then
      (frame ns (raw.drop n)).map (fun rest => raw.take n :: rest)
    else none

theorem frame_back (chunks : List (List Byte)) :
    frame (chunks.map List.length) chunks.flatten = some chunks := by
  induction chunks with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, frame, List.length_append,
      Nat.le_add_right, ite_true, List.take_left, List.drop_left, ih, Option.map_some]

theorem frame_iff (sizes : List Nat) (raw : List Byte) (chunks : List (List Byte)) :
    frame sizes raw = some chunks ↔ chunks.map List.length = sizes ∧ chunks.flatten = raw := by
  refine ⟨?_, fun ⟨a,b⟩ => a ▸ b ▸ frame_back chunks⟩
  induction sizes generalizing raw chunks with
  | nil => cases raw <;> simp [frame] <;> grind
  | cons n ns ih =>
    simp only [frame]
    split
    · rename_i ok
      intro h
      obtain ⟨xs, good, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨sizes, flat⟩ := ih _ _ good
      simp only [List.map_cons, List.flatten_cons, List.length_take_of_le ok, sizes, flat,
        List.take_append_drop, and_self]
    · simp

theorem wrong_length {sizes : List Nat} {raw : List Byte}
    (bad : raw.length ≠ sizes.sum) : frame sizes raw = none := by
  cases ok : frame sizes raw with
  | none => rfl
  | some chunks =>
    obtain ⟨sizes,flat⟩ := (frame_iff _ _ _).mp ok
    exact False.elim (bad (by rw [← sizes, ← flat, List.length_flatten]))

/-- Least significant octet first, with a fixed number of octets per word. -/
def little : Nat → Nat → List Byte
  | 0, _ => []
  | n+1, x => ⟨x % 256, Nat.mod_lt _ (by decide)⟩ :: little n (x / 256)

def readLittle : List Byte → Nat
  | [] => 0
  | b :: bs => b.val + 256 * readLittle bs

theorem little_length (w x : Nat) : (little w x).length = w := by
  induction w generalizing x <;> simp [little, *]

theorem little_roundtrip {w x : Nat} (bound : x < 256 ^ w) : readLittle (little w x) = x := by
  induction w generalizing x with
  | zero => simp at bound; simp [little, readLittle, bound]
  | succ n ih =>
    rw [Nat.pow_succ] at bound
    have fits := (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr bound
    exact congrArg (fun y => x%256 + 256*y) (ih fits) |>.trans (Nat.mod_add_div x 256)

theorem ieee_roundtrip (w : Nat) (x : BitVec (8*w)) :
    readLittle (little w x.toNat) = x.toNat := by
  apply little_roundtrip
  have h := x.isLt
  rw [Nat.pow_mul] at h
  exact h

def block (w : Nat) (xs : List (BitVec (8*w))) : List Byte :=
  xs.flatMap fun x => little w x.toNat

theorem block_length (w : Nat) (xs : List (BitVec (8*w))) :
    (block w xs).length = xs.length*w := by
  induction xs with
  | nil => simp [block]
  | cons x xs ih =>
    change (little w x.toNat ++ block w xs).length = (xs.length+1)*w
    rw [List.length_append, little_length, ih, Nat.succ_mul xs.length w, Nat.add_comm w]

theorem matrices (w : Nat) (xs : List (List (BitVec (8*w)))) :
    frame (xs.map fun a => a.length*w) (xs.map (block w)).flatten = some (xs.map (block w)) := by
  simpa only [List.map_map, Function.comp_def, block_length] using frame_back (xs.map (block w))

/-- Conditional on the arithmetic engines respecting the existing strict
    semantics, the raw GPU and reference outputs agree byte for byte. -/
theorem raw32 {spec cpu gpu : TensorBytes.Engine}
    (hc : TensorBytes.Strict spec cpu) (hg : TensorBytes.Strict spec gpu)
    (s : Shape) (env : TensorBytes.Inputs) (e : TensorBytes.Expr) :
    block 4 (TensorBytes.run s true gpu env e) = block 4 (TensorBytes.run s false cpu env e) ∧
    (block 4 (TensorBytes.run s true gpu env e)).length = s.area*4 := by
  rw [← (TensorBytes.outputs_equal hc hc hg s env e).2, block_length, TensorBytes.length]
  exact ⟨rfl, rfl⟩

theorem raw64 {spec cpu gpu : Tensor64.Engine}
    (hc : Tensor64.Strict spec cpu) (hg : Tensor64.Strict spec gpu)
    (s : Shape) (env : Nat → Tensor64.Grid) (e : TensorBytes.Expr) :
    block 8 (Tensor64.run s true gpu env e) = block 8 (Tensor64.run s false cpu env e) ∧
    (block 8 (Tensor64.run s true gpu env e)).length = s.area*8 := by
  rw [Tensor64.outputs_equal hg hc s true false env e, block_length]
  simp only [Tensor64.run, List.length_map, List.length_range, and_self]

theorem nan32 {x : TensorBytes.Word} (bad : TensorBytes.IsNaN x) :
    little 4 (TensorBytes.normalize x).toNat = [0, 0, 192, 127] := by
  rw [TensorBytes.nan_output bad]
  rfl

theorem nan64 {x : Binary64.Bits} (bad : Binary64.isNaN x) :
    little 8 (Tensor64.publish x).toNat = [0, 0, 0, 0, 0, 0, 248, 127] := by
  rw [Tensor64.publish_eq, Binary64.observe, ite_eq_left bad]
  rfl

/-- One delimiter after each field including the last field of the matrix. -/
def separator (cols p : Nat) : Byte := if p % cols + 1 = cols then 10 else 44

theorem row_delimiter {s : Shape} {i j : Nat} (live : s.inside i j) :
    separator s.cols (s.index i j) = if j+1 = s.cols then 10 else 44 := by
  rw [separator, (to_coordinates live).2]

theorem last_delimiter {s : Shape} (ok : Valid s) :
    separator s.cols (s.index (s.rows-1) (s.cols-1)) = 10 := by
  have a := ok.1
  have b := ok.2.1
  rw [row_delimiter (by constructor <;> omega), ite_eq_left (by omega)]

theorem host_bounds {s : Shape} (valid : Valid s) {scratch width : Nat}
    (work : scratch ≤ 2^26) (format : width = 4 ∨ width = 8) :
    0 < s.area*width ∧ s.area*width ≤ 2^27 ∧ scratch*width ≤ 2^29 ∧ s.area*32 ≤ 2^29 := by
  have size := valid.2.2
  have pos : 0 < s.area := Nat.mul_pos valid.1 valid.2.1
  rcases format with rfl | rfl <;> omega

/-- Up to 31 text bytes and a terminator fit before overwriting the
    terminator with the delimiter and advancing to the following field. -/
theorem text_step {count p used digits : Nat} (live : p < count) (prior : used ≤ p*32)
    (short : digits < 32) :
    used+32 ≤ count*32 ∧ used+digits < count*32 ∧ used+digits+1 ≤ (p+1)*32 := by omega

/-- Use a private optional result for the driver commit. None means the
    application must not use any values in the output buffer. -/
theorem commit_iff (candidate : Option α) (sync copied : Bool)
    (release : Resource → Bool) (held : Nat) (r : α) :
    commit none (candidate.map some) sync copied release held = some r ↔
      candidate = some r ∧ (sync = true ∧ copied = true) ∧
      ∀ a ∈ obtainOrder.take held, release a = true := by
  rw [← (release_order release held).2, ← Bool.and_eq_true, ← Bool.and_eq_true]
  simp only [commit, GpuImage.publish]
  split <;> rename_i h <;> cases candidate <;> simp [h]

/-- Preflight includes stream mode, argument checks, host allocations and
    successful reads. Rendering may itself fail before the first write. -/
def request (ready : Bool) (sizes : List Nat) (raw : List Byte)
    (submit : List (List Byte) → Option α) (sync copied : Bool)
    (release : Resource → Bool) (held : Nat) (render : α → Option (List Byte)) :
    Option (List Byte) := do
  if !ready then none else
    let chunks ← frame sizes raw
    let r ← commit none ((submit chunks).map some) sync copied release held
    render r

theorem request_iff (ready : Bool) (sizes : List Nat) (raw : List Byte)
    (submit : List (List Byte) → Option α) (sync copied : Bool)
    (release : Resource → Bool) (held : Nat) (render : α → Option (List Byte))
    (payload : List Byte) :
    request ready sizes raw submit sync copied release held render = some payload ↔
      ready = true ∧ ∃ chunks, (chunks.map List.length = sizes ∧ chunks.flatten = raw) ∧
      ∃ r, (submit chunks = some r ∧ (sync = true ∧ copied = true) ∧
      ∀ a ∈ obtainOrder.take held, release a = true) ∧ render r = some payload := by
  cases ready <;> simp [request, Option.bind_eq_some_iff, frame_iff, commit_iff]

#print axioms frame_iff
#print axioms wrong_length
#print axioms ieee_roundtrip
#print axioms matrices
#print axioms raw32
#print axioms raw64
#print axioms nan32
#print axioms nan64
#print axioms row_delimiter
#print axioms last_delimiter
#print axioms host_bounds
#print axioms text_step
#print axioms request_iff

end Sator.TensorProgram
