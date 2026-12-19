import Tensor64

/-!
The standalone CPU program reads exactly the declared matrices. Its
caller and workers traverse disjoint regions of a shared result.
-/
namespace Sator.TensorNative
open Tensor

/-! Little-endian transport independent of the host byte order. -/
abbrev Word (width : Nat) := BitVec (8 * width)

def octets : Nat → Nat → List Nat
  | 0, _ => []
  | w+1, v => v % 256 :: octets w (v / 256)

def number : List Nat → Nat
  | [] => 0
  | x::xs => x + 256 * number xs

def writeWord {w : Nat} (x : Word w) := octets w x.toNat
def readWord (w : Nat) (bs : List Nat) : Word w := BitVec.ofNat _ (number bs)

theorem byte_count (w n : Nat) : (octets w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [octets, ih]

theorem byte_range (w n b : Nat) (appears : b ∈ octets w n) : b < 256 := by
  induction w generalizing n with
  | zero => simp [octets] at appears
  | succ w ih =>
    rcases List.mem_cons.mp appears with h|h
    · exact h ▸ Nat.mod_lt _ (by decide)
    · exact ih _ h

theorem little_endian (w n : Nat) (fits : n < 256^w) : number (octets w n) = n := by
  induction w generalizing n with
  | zero => simp only [Nat.pow_zero] at fits; simp [octets, number]; omega
  | succ w ih =>
    rw [Nat.pow_succ] at fits
    rw [octets, number, ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr fits)]
    exact Nat.mod_add_div n 256

theorem word_roundtrip {w : Nat} (x : Word w) : readWord w (writeWord x) = x := by
  have bound : x.toNat < 256^w := by simpa [Nat.pow_mul] using x.isLt
  rw [readWord, writeWord, little_endian _ _ bound, BitVec.ofNat_toNat]
  exact BitVec.setWidth_eq _

/-! Exact input partition. The empty size list consumes EOF only. -/
variable {α : Type}

def split : List Nat → List α → Option (List (List α))
  | [], [] => some []
  | [], _::_ => none
  | n::ns, xs =>
    if n ≤ xs.length then (split ns (xs.drop n)).map (xs.take n :: ·)
    else none

theorem rebuild (parts : List (List α)) :
    split (parts.map List.length) parts.flatten = some parts := by
  induction parts with
  | nil => rfl
  | cons xs rest ih =>
    simp [split, ih]

theorem exact_split {sizes : List Nat} {xs : List α} {parts : List (List α)}
    (ok : split sizes xs = some parts) :
    parts.map List.length = sizes ∧ parts.flatten = xs ∧ sizes.sum = xs.length := by
  induction sizes generalizing parts xs with
  | nil =>
    cases xs <;> simp [split] at ok
    simp [ok]
  | cons n ns ih =>
    rw [split] at ok
    split at ok
    · rename_i live
      cases h : split ns (xs.drop n) with
      | none => simp [h] at ok
      | some rest =>
        simp only [h, Option.map_some, Option.some.injEq] at ok
        subst parts
        obtain ⟨sizes, values, len⟩ := ih h
        simp only [List.length_drop] at len
        simp [sizes, values, Nat.min_eq_left live, List.take_append_drop, len, live]
    · contradiction

theorem split_unique {sizes : List Nat} {xs : List α} {a b : List (List α)}
    (left : a.map List.length = sizes) (right : b.map List.length = sizes)
    (one : a.flatten = xs) (two : b.flatten = xs) : a = b := by
  have l := rebuild a
  have r := rebuild b
  rw [left, one] at l
  rw [right, two] at r
  exact Option.some.inj (l.symm.trans r)

theorem split_complete {sizes : List Nat} {xs : List α} (ok : sizes.sum = xs.length) :
    ∃ parts, split sizes xs = some parts := by
  induction sizes generalizing xs with
  | nil =>
    cases xs
    · exact ⟨[], rfl⟩
    · simp at ok
  | cons n ns ih =>
    rw [List.sum_cons] at ok
    obtain ⟨rest,h⟩ := ih (xs := xs.drop n) (by rw [List.length_drop]; omega)
    exact ⟨xs.take n :: rest, by rw [split, ite_eq_left (by omega), h]; rfl⟩

def stream {w : Nat} (xs : List (Word w)) := (xs.map writeWord).flatten

def read (w : Nat) (sizes bytes : List Nat) : Option (List (List (Word w))) := do
  let words ← split (List.replicate sizes.sum w) bytes
  split sizes (words.map (readWord w))

theorem uniform {w : Nat} (xs : List (Word w)) :
    (xs.map writeWord).map List.length = List.replicate xs.length w := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, ih, List.length_cons, List.replicate_succ]
    simp [writeWord, byte_count]

theorem stream_size {w : Nat} (xs : List (Word w)) :
    (stream xs).length = xs.length * w := by
  have h := (exact_split (rebuild (xs.map writeWord))).2.2
  rw [uniform] at h
  simpa [stream] using h.symm

theorem chunk_order {w : Nat} (parts : List (List (Word w))) :
    (parts.map stream).flatten = stream parts.flatten := by
  induction parts with
  | nil => rfl
  | cons xs rest ih => simp only [List.map_cons, List.flatten_cons, ih]; simp [stream]

theorem exact_length {w : Nat} (sizes bytes : List Nat)
    (n : bytes.length = sizes.sum * w) :
    ∃ args, read w sizes bytes = some args ∧ args.map List.length = sizes := by
  obtain ⟨words, hw⟩ := split_complete (sizes := List.replicate sizes.sum w) (xs := bytes)
    (by simp [n])
  have count := congrArg List.length (exact_split hw).1
  simp only [List.length_map, List.length_replicate] at count
  obtain ⟨args, ha⟩ := split_complete (sizes := sizes) (xs := words.map (readWord w))
    (by rw [List.length_map, count])
  exact ⟨args, by rw [read,hw]; exact ha, (exact_split ha).1⟩

theorem message {w : Nat} (inputs : List (List (Word w))) :
    read w (inputs.map List.length) (stream inputs.flatten) = some inputs := by
  have hs := rebuild (inputs.flatten.map writeWord)
  rw [uniform, ← (exact_split (rebuild inputs)).2.2] at hs
  have inverse : ∀ x : Word w, readWord w (writeWord x) = x := word_roundtrip
  rw [read, stream, hs]
  change split (inputs.map List.length) ((inputs.flatten.map writeWord).map (readWord w)) = _
  rw [List.map_map]
  rw [show (readWord w ∘ writeWord : Word w → Word w) = id from funext inverse,
      List.map_id, rebuild]

theorem length_error {w : Nat} {sizes bytes : List Nat}
    (wrong : bytes.length ≠ sizes.sum * w) : read w sizes bytes = none := by
  unfold read
  cases h : split (List.replicate sizes.sum w) bytes with
  | none => rfl
  | some parts => exact False.elim (wrong (by simpa using (exact_split h).2.2.symm))

theorem rejects_suffix {w : Nat} (inputs : List (List (Word w))) (b : Nat) (tail : List Nat) :
    read w (inputs.map List.length) (stream inputs.flatten ++ b :: tail) = none := by
  apply length_error
  rw [List.length_append, stream_size, (exact_split (rebuild inputs)).2.2]
  simp

def response (w : Nat) (sizes bytes : List Nat)
    (run : List (List (Word w)) → Option (List (Word w))) : Option (List Nat) := do
  let inputs ← read w sizes bytes
  let result ← run inputs
  return stream result

theorem complete {w : Nat} (inputs : List (List (Word w)))
    (run : List (List (Word w)) → Option (List (Word w))) :
    response w (inputs.map List.length) (stream inputs.flatten) run =
      (run inputs).map stream := by
  rw [response, message]
  change (run inputs).bind (fun ys => some (stream ys)) = _
  cases run inputs <;> rfl

theorem failed {w : Nat} {sizes bytes : List Nat}
    (run : List (List (Word w)) → Option (List (Word w)))
    (bad : read w sizes bytes = none ∨
      ∃ args, read w sizes bytes = some args ∧ run args = none) :
    response w sizes bytes run = none := by
  rcases bad with h|⟨args,h,k⟩
  · rw [response, h]; rfl
  · simp [response, h, k]

/-! Checked views and disjoint row assignments. -/
theorem stride (s : Shape) (i j : Nat) :
    i * s.index (axis s.rows 1) 0 + j * axis s.cols 1 =
      s.index (axis s.rows i) (axis s.cols j) := by
  by_cases r : s.rows = 1 <;> by_cases c : s.cols = 1 <;> simp [axis, Shape.index, r, c]

theorem region {width count offset : Nat} (kind : width = 4 ∨ width = 8)
    (fits : count ≤ 2^24) (live : offset < count) :
    width*offset + width ≤ width*count ∧ width*count ≤ 2^27 := by
  rcases kind with rfl|rfl <;> omega

theorem io_block {width remaining : Nat} (kind : width = 4 ∨ width = 8)
    (more : remaining > 0) :
    let count := min remaining (8192/width)
    0 < count ∧ count * width ≤ 8192 ∧ remaining - count < remaining := by
  rcases kind with rfl|rfl <;> dsimp only <;> omega

def ceiling (n width : Nat) := (n + width - 1)/width
def block (rows workers : Nat) := ceiling (ceiling rows workers) 4 * 4

theorem capacity {rows workers : Nat} (positive : 0 < workers) :
    rows ≤ block rows workers * workers := by
  have first : rows ≤ ceiling rows workers * workers := by
    have h := Nat.mod_lt (rows+workers-1) positive
    have e := Nat.div_add_mod' (rows+workers-1) workers
    unfold ceiling
    omega
  apply Nat.le_trans first
  apply Nat.mul_le_mul_right
  unfold block ceiling
  omega

theorem assignment {rows workers i : Nat} (positive : 0 < workers)
    (limit : workers ≤ 16) (live : i < rows) :
    let width := block rows workers
    i / width < workers ∧ workers - 1 ≤ 15 ∧
    i % width < min width (rows - i / width * width) ∧
    i / width * width + i % width = i := by
  have bound := capacity (rows := rows) positive
  have pos : 0 < block rows workers := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, Nat.zero_mul] at bound
    omega
  obtain ⟨_, clipped, equation⟩ := chunk_cover _ _ _ pos live
  refine ⟨?_, by omega, clipped, equation⟩
  rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]
  exact Nat.lt_of_lt_of_le live bound

theorem tile {rows cols i j : Nat} (ri : i < rows) (cj : j < cols) :
    i % 4 < min 4 (rows - i/4*4) ∧ j % 32 < min 32 (cols - j/32*32) ∧
    i/4*4 + i%4 = i ∧ j/32*32 + j%32 = j := by
  obtain ⟨_, r, a⟩ := chunk_cover 4 i rows (by decide) ri
  obtain ⟨_, c, b⟩ := chunk_cover 32 j cols (by decide) cj
  exact ⟨r, c, a, b⟩

theorem unique_owner {s : Shape} {size x y a b i j : Nat}
    (left : s.inside (x*size+a) i) (right : s.inside (y*size+b) j)
    (p : a < size) (q : b < size)
    (same : s.index (x*size+a) i = s.index (y*size+b) j) :
    x = y ∧ a = b ∧ i = j := by
  obtain ⟨r,c⟩ := no_write_alias left right same
  obtain ⟨tx,ty⟩ := chunk_unique _ _ _ _ p r
  obtain ⟨u,v⟩ := chunk_unique _ _ _ _ q rfl
  exact ⟨tx.symm.trans u, ty.symm.trans v, c⟩

theorem binary32 {spec cpu native : TensorBytes.Engine} (a : TensorBytes.Strict spec cpu)
    (b : TensorBytes.Strict spec native) (s : Shape) (env : TensorBytes.Inputs)
    (x : TensorBytes.Expr) :
    stream (w := 4) (TensorBytes.run s false cpu env x) =
      stream (w := 4) (TensorBytes.run s false native env x) := by
  rw [(TensorBytes.outputs_equal a b b s env x).1]

theorem binary64 {spec cpu native : Tensor64.Engine} (a : Tensor64.Strict spec cpu)
    (b : Tensor64.Strict spec native) (s : Shape) (env : Nat → Tensor64.Grid)
    (x : TensorBytes.Expr) :
    stream (w := 8) (Tensor64.run s false cpu env x) =
      stream (w := 8) (Tensor64.run s false native env x) := by
  rw [Tensor64.outputs_equal a b s false false env x]

#print axioms byte_count
#print axioms byte_range
#print axioms little_endian
#print axioms word_roundtrip
#print axioms rebuild
#print axioms exact_split
#print axioms split_unique
#print axioms split_complete
#print axioms uniform
#print axioms stream_size
#print axioms chunk_order
#print axioms exact_length
#print axioms message
#print axioms length_error
#print axioms rejects_suffix
#print axioms complete
#print axioms failed
#print axioms stride
#print axioms region
#print axioms io_block
#print axioms capacity
#print axioms assignment
#print axioms tile
#print axioms unique_owner
#print axioms binary32
#print axioms binary64
end Sator.TensorNative
