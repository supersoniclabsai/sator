import IndexedMemory

/-!
Binary requests for checked procedures. The parser supplies field widths,
column addresses and mutability. Positions in the following lists model
wire order and can be consumed incrementally.
-/
namespace Sator.IndexedBytes
open IndexedMemory

abbrev Byte := Fin 256

def little : Nat → Nat → List Byte
  | 0, _ => []
  | w+1, x => ⟨x % 256, Nat.mod_lt _ (by decide)⟩ :: little w (x / 256)

def value : List Byte → Nat
  | [] => 0
  | b :: bs => b.val + 256 * value bs

theorem little_length (w x : Nat) : (little w x).length = w := by
  induction w generalizing x <;> simp [little, *]

theorem little_value {w x : Nat} (fits : x < 256^w) : value (little w x) = x := by
  induction w generalizing x with
  | zero => simp at fits; simp [little, value, fits]
  | succ w ih =>
    rw [Nat.pow_succ] at fits
    simp only [little, value]
    rw [ih (by omega), Nat.mod_add_div]

theorem value_little (bs : List Byte) :
    little bs.length (value bs) = bs ∧ value bs < 256^bs.length := by
  induction bs with
  | nil => exact ⟨rfl, by decide⟩
  | cons b bs ih =>
    have small := b.isLt
    have hi : (b.val + 256 * value bs) / 256 = value bs := by omega
    have lo : (⟨(b.val + 256 * value bs) % 256, Nat.mod_lt _ (by decide)⟩ : Byte) = b :=
      Fin.ext (by dsimp; omega)
    simp only [List.length_cons, value, little, Nat.pow_succ]
    rw [lo, hi, ih.1]
    exact ⟨rfl, by omega⟩

inductive Width where | u32 | u64

def Width.bytes : Width → Nat
  | .u32 => 4
  | .u64 => 8

structure Field (k : Nat) where
  col : Fin k
  width : Width

/-- Both Ptr and Fin use the index case. Pointer origins are checked
once on the typed procedure before producing this schema. -/
inductive Arg (k : Nat) where
  | word (width : Width)
  | index
  | region (writable : Bool) (fields : List (Field k))

inductive Slot (n k : Nat) where
  | word (width : Width)
  | index
  | cell (row : Fin n) (field : Field k)

variable {n k : Nat}

def Slot.width : Slot n k → Width
  | .word w => w
  | .index => .u32
  | .cell _ f => f.width

def Slot.valid : Slot n k → Nat → Bool
  | .index, x => decide (x < n)
  | _, _ => true

inductive Fits : List (Slot n k) → List Nat → Prop where
  | nil : Fits [] []
  | cons {s : Slot n k} {x : Nat} {ss xs}
      (head : x < 256^s.width.bytes ∧ s.valid x = true)
      (tail : Fits ss xs) : Fits (s :: ss) (x :: xs)

def size (ss : List (Slot n k)) := (ss.map (fun s => s.width.bytes)).sum

def encode : List (Slot n k) → List Nat → List Byte
  | s :: ss, x :: xs => little s.width.bytes x ++ encode ss xs
  | _, _ => []

def decode : List (Slot n k) → List Byte → Option (List Nat)
  | [], data => if data.isEmpty then some [] else none
  | s :: ss, data =>
    if s.width.bytes ≤ data.length then
      let x := value (data.take s.width.bytes)
      if s.valid x then (decode ss (data.drop s.width.bytes)).map (x :: ·) else none
    else none

theorem encode_length {ss : List (Slot n k)} {xs : List Nat} (fits : Fits ss xs) :
    (encode ss xs).length = size ss := by
  induction fits with
  | nil => rfl
  | cons _ _ ih =>
    rw [encode, List.length_append, little_length, ih]
    simp [size]

theorem decode_encode {ss : List (Slot n k)} {xs : List Nat} (fits : Fits ss xs) :
    decode ss (encode ss xs) = some xs := by
  induction fits with
  | nil => rfl
  | @cons s x ss xs ok _ ih =>
    have len := little_length s.width.bytes x
    have take := List.take_left (l₁ := little s.width.bytes x) (l₂ := encode ss xs)
    have drop := List.drop_left (l₁ := little s.width.bytes x) (l₂ := encode ss xs)
    rw [len] at take drop
    rw [encode, decode, ite_eq_left (by rw [List.length_append, len]; omega)]
    simp only [take, drop, little_value ok.1, ok.2, ite_true, ih]
    rfl

theorem encode_decode {ss : List (Slot n k)} {xs : List Nat} {data : List Byte}
    (ok : decode ss data = some xs) : Fits ss xs ∧ encode ss xs = data := by
  induction ss generalizing data xs with
  | nil =>
    cases data <;> simp [decode] at ok
    subst xs
    exact ⟨.nil, rfl⟩
  | cons s ss ih =>
    rw [decode] at ok
    split at ok
    · rename_i len
      dsimp only at ok
      split at ok
      · rename_i valid
        obtain ⟨ys, next, rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨fits, rest⟩ := ih next
        have first := value_little (data.take s.width.bytes)
        rw [List.length_take_of_le len] at first
        refine ⟨.cons ⟨first.2, valid⟩ fits, ?_⟩
        rw [encode, first.1, rest, List.take_append_drop]
      · contradiction
    · contradiction

theorem indices {ss : List (Slot n k)} {xs : List Nat} (fits : Fits ss xs)
    {x : Nat} (atIndex : (.index, x) ∈ ss.zip xs) : x < n := by
  induction fits with
  | nil => contradiction
  | cons ok _ ih =>
    rcases List.mem_cons.mp atIndex with head | tail
    · cases head
      exact of_decide_eq_true ok.2
    · exact ih tail

def Arg.fields : Arg k → List (Field k)
  | .region _ fs => fs
  | _ => []

def Arg.fixed : Arg k → Nat
  | .region .. => 0
  | _ => 1

structure Schema (k : Nat) where
  args : List (Arg k)
  columns : 1 ≤ k ∧ k ≤ 64
  count : args.length ≤ 47
  writable : ∃ fs, .region true fs ∈ args
  layout : (args.flatMap Arg.fields).map Field.col = List.finRange k

/-- Visit the whole region in row order, then continue to the next argument. -/
def region (n : Nat) (fs : List (Field k)) : List (Slot n k) :=
  (List.finRange n).flatMap (fun i => fs.map (Slot.cell i))

def inputs (n : Nat) : Arg k → List (Slot n k)
  | .index => [.index]
  | .word w => [.word w]
  | .region _ fs => region n fs

def outputs (n : Nat) : Arg k → List (Slot n k)
  | .region true fs => region n fs
  | _ => []

def payload (s : Schema k) (n : Nat) := s.args.flatMap (inputs n)
def results (s : Schema k) (n : Nat) := s.args.flatMap (outputs n)

theorem region_length (n : Nat) (fs : List (Field k)) :
    (region n fs).length = n * fs.length := by
  have rows (is : List (Fin n)) :
      (is.flatMap (fun i => fs.map (Slot.cell i))).length = is.length * fs.length := by
    induction is with
    | nil => simp
    | cons i is ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_map,
        List.length_cons, Nat.succ_mul, Nat.add_comm fs.length]
  rw [region, rows, List.length_finRange]

theorem columns (s : Schema k) : (s.args.flatMap Arg.fields).length = k := by
  simpa using congrArg List.length s.layout

theorem fixed_le (args : List (Arg k)) : (args.map Arg.fixed).sum ≤ args.length := by
  induction args with
  | nil => simp
  | cons a args ih =>
    cases a <;> simp only [List.map_cons, List.sum_cons, List.length_cons, Arg.fixed] <;> omega

theorem scalars (s : Schema k) : (s.args.map Arg.fixed).sum ≤ 46 := by
  obtain ⟨fs, mem⟩ := s.writable
  obtain ⟨a,b,h⟩ := List.mem_iff_append.mp mem
  have cap := s.count
  rw [h, List.length_append, List.length_cons] at cap
  rw [h, List.map_append, List.sum_append, List.map_cons, List.sum_cons, Arg.fixed]
  have := fixed_le a
  have := fixed_le b
  omega

theorem payload_length (s : Schema k) (n : Nat) :
    (payload s n).length = (s.args.map Arg.fixed).sum + n*k := by
  have each (args : List (Arg k)) : (args.flatMap (inputs n)).length =
      (args.map Arg.fixed).sum + n * (args.flatMap Arg.fields).length := by
    induction args with
    | nil => simp
    | cons a args ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
        Nat.mul_add, ih]
      cases a <;> simp only [inputs, Arg.fields, Arg.fixed, region_length, List.length_cons,
        List.length_nil, Nat.mul_zero] <;> omega
  rw [payload, each, columns]

theorem results_length (s : Schema k) (n : Nat) :
    (results s n).length ≤ n*k := by
  have each (args : List (Arg k)) :
      (args.flatMap (outputs n)).length ≤ n * (args.flatMap Arg.fields).length := by
    induction args with
    | nil => simp
    | cons a args ih =>
      simp only [List.flatMap_cons, List.length_append, Nat.mul_add]
      apply Nat.add_le_add _ ih
      cases a with
      | region write fs => cases write <;> simp [outputs, Arg.fields, region_length]
      | _ => simp [outputs]
  simpa only [results, columns] using each s.args

def cellsLimit : Nat := 1048576

def inputSize (s : Schema k) (n : Nat) := 4 + size (payload s n)
def outputSize (s : Schema k) (n : Nat) := size (results s n)

theorem size_le (ss : List (Slot n k)) : size ss ≤ 8 * ss.length := by
  induction ss with
  | nil => simp [size]
  | cons s ss ih =>
    have h : s.width.bytes ≤ 8 := by cases s.width <;> decide
    change s.width.bytes + size ss ≤ _
    rw [List.length_cons]
    omega

theorem input_bound (s : Schema k) (room : n*k ≤ cellsLimit) :
    inputSize s n ≤ 8388980 := by
  have sz := size_le (payload s n)
  rw [payload_length] at sz
  have := scalars s
  unfold inputSize
  unfold cellsLimit at room
  omega

theorem output_bound (s : Schema k) (room : n*k ≤ cellsLimit) :
    outputSize s n ≤ 8388608 := by
  have sz := size_le (results s n)
  have count := results_length s n
  unfold outputSize
  unfold cellsLimit at room
  omega

/-! Each accepted message consists of exactly one U32 count and the
payload that its count and static argument types require. The cell
budget is tested before expanding any dynamic rows. -/

def packet (s : Schema k) (n : Nat) (xs : List Nat) :=
  little 4 n ++ encode (payload s n) xs

def read (s : Schema k) (data : List Byte) : Option (Nat × List Nat) :=
  if 4 ≤ data.length then
    let count := value (data.take 4)
    if count*k ≤ cellsLimit then
      (decode (payload s count) (data.drop 4)).map (Prod.mk count)
    else none
  else none

theorem header (n : Nat) (tail : List Byte) (fits : n < 2^32) :
    value ((little 4 n ++ tail).take 4) = n ∧ (little 4 n ++ tail).drop 4 = tail := by
  have take := List.take_left (l₁ := little 4 n) (l₂ := tail)
  have drop := List.drop_left (l₁ := little 4 n) (l₂ := tail)
  rw [little_length] at take drop
  exact ⟨(congrArg value take).trans (little_value (w := 4) fits), drop⟩

theorem packet_length {s : Schema k} {xs : List Nat} (fits : Fits (payload s n) xs) :
    (packet s n xs).length = inputSize s n := by
  rw [packet, List.length_append, little_length, encode_length fits]
  rfl

theorem count_fits (s : Schema k) (room : n*k ≤ cellsLimit) : n < 2^32 := by
  have positive := s.columns.1
  have h := Nat.mul_le_mul_left n positive
  unfold cellsLimit at room
  rw [Nat.mul_one] at h
  omega

theorem packet_roundtrip {s : Schema k} {xs : List Nat}
    (room : n*k ≤ cellsLimit) (fits : Fits (payload s n) xs) :
    read s (packet s n xs) = some (n,xs) := by
  obtain ⟨hc, body⟩ := header n (encode (payload s n) xs) (count_fits s room)
  rw [packet, read, ite_eq_left (by rw [List.length_append, little_length]; omega)]
  dsimp only
  rw [hc, body, ite_eq_left room, decode_encode fits]
  rfl

theorem accepted {s : Schema k} {data : List Byte} {xs : List Nat}
    (ok : read s data = some (n, xs)) :
    n = value (data.take 4) ∧ n*k ≤ cellsLimit ∧ Fits (payload s n) xs ∧
    packet s n xs = data := by
  rw [read] at ok
  split at ok
  · rename_i len
    dsimp only at ok
    split at ok
    · rename_i room
      obtain ⟨_, parsed, eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      obtain ⟨fits, rest⟩ := encode_decode parsed
      refine ⟨rfl, room, fits, ?_⟩
      have first := (value_little (data.take 4)).1
      rw [List.length_take_of_le len] at first
      rw [packet, first, rest, List.take_append_drop]
    · contradiction
  · contradiction

theorem length_error {s : Schema k} {data : List Byte}
    (bad : data.length ≠ inputSize s (value (data.take 4))) : read s data = none := by
  cases ok : read s data with
  | none => rfl
  | some arg =>
    obtain ⟨n,xs⟩ := arg
    obtain ⟨count,_,fits,exactData⟩ := accepted ok
    exact False.elim (bad (by rw [← count, ← exactData, packet_length fits]))

theorem truncated {s : Schema k} {xs : List Nat}
    (room : n*k ≤ cellsLimit) (fits : Fits (payload s n) xs)
    {l : Nat} (cut : l < (packet s n xs).length) :
    read s ((packet s n xs).take l) = none := by
  have len : ((packet s n xs).take l).length = l := List.length_take_of_le (by omega)
  by_cases small : l < 4
  · rw [read, ite_eq_right (by omega)]
  apply length_error
  rw [len, List.take_take, Nat.min_eq_left (by omega)]
  have hc : value ((packet s n xs).take 4) = n := (header _ _ (count_fits s room)).1
  rw [hc, ← packet_length fits]
  exact Nat.ne_of_lt cut

theorem excess {s : Schema k} {xs : List Nat}
    (room : n*k ≤ cellsLimit) (fits : Fits (payload s n) xs) (b : Byte) (tail : List Byte) :
    read s (packet s n xs ++ b :: tail) = none := by
  apply length_error
  have hc : value ((packet s n xs ++ b :: tail).take 4) = n := by
    rw [packet, List.append_assoc]
    exact (header _ _ (count_fits s room)).1
  rw [hc, List.length_append, packet_length fits, List.length_cons]
  omega

theorem over_budget {s : Schema k} {data : List Byte}
    (tooBig : cellsLimit < value (data.take 4)*k) : read s data = none := by
  simp [read, Nat.not_le_of_gt tooBig]

theorem invalid_index {s : Schema k} {data : List Byte} {xs : List Nat} {x : Nat}
    (atIndex : (.index, x) ∈ (payload s n).zip xs) (bad : n ≤ x) :
    read s data ≠ some (n,xs) := by
  intro ok
  exact Nat.not_lt_of_ge bad (indices (accepted ok).2.2.1 atIndex)

/-- Reject an out-of-range index directly in the bytes, including when
it follows a mix of scalar and vector fields. -/
theorem index_error (before after : List (Slot n k)) (data : List Byte)
    (bad : n ≤ value ((data.drop (size before)).take 4)) :
    decode (before ++ .index :: after) data = none := by
  induction before generalizing data with
  | nil =>
    have out : ¬value (data.take 4) < n := Nat.not_lt_of_ge bad
    simp [decode, Slot.width, Width.bytes, Slot.valid, out]
  | cons s ss ih =>
    have fail := ih (data.drop s.width.bytes) (by
      rw [List.drop_drop]
      simpa only [size, List.map_cons, List.sum_cons] using bad)
    simp [decode, fail]

/-- Validation is pure. The only call to the state transition follows
complete input consumption, bounds checks and the declared preconditions. -/
def dispatch {σ : Type} (s : Schema k) (pre : Nat → List Nat → Bool)
    (commit : Nat → List Nat → σ → σ × List Byte) (data : List Byte) (state : σ) :
    σ × Option (List Byte) :=
  match read s data with
  | some (count, xs) =>
    if pre count xs then
      let r := commit count xs state
      (r.1, some r.2)
    else (state, none)
  | none => (state, none)

theorem rejected_unchanged {σ : Type} (s : Schema k) (pre : Nat → List Nat → Bool)
    (commit : Nat → List Nat → σ → σ × List Byte) (data : List Byte) (state : σ)
    (fail : ∀ m xs, read s data = some (m, xs) → pre m xs = false) :
    dispatch s pre commit data state = (state, none) := by
  unfold dispatch
  split
  · rename_i m xs ok
    rw [fail m xs ok]
    rfl
  · rfl

theorem validated {σ : Type} {s : Schema k} {pre : Nat → List Nat → Bool}
    {commit : Nat → List Nat → σ → σ × List Byte} {data out : List Byte} {state state' : σ}
    (ok : dispatch s pre commit data state = (state', some out)) :
    ∃ m xs, read s data = some (m, xs) ∧ data.length = inputSize s m ∧
      m*k ≤ cellsLimit ∧ (∀ x, (.index, x) ∈ (payload s m).zip xs → x < m) ∧
      pre m xs ∧ commit m xs state = (state', out) := by
  unfold dispatch at ok
  split at ok
  · rename_i m xs parsed
    split at ok
    · rename_i legal
      obtain ⟨_,room,fits,exactData⟩ := accepted parsed
      refine ⟨m, xs, parsed, by rw [← exactData, packet_length fits], room,
        fun _ h => indices fits h, legal, ?_⟩
      cases ok
      rfl
    · cases ok
  · cases ok

/-! Results expose the declared word width at every selected column. -/
def observe (m : Store n k) : Slot n k → Nat
  | .cell i f => (BitVec.ofNat (8*f.width.bytes) (m i f.col)).toNat
  | _ => 0

def response (s : Schema k) (m : Store n k) :=
  encode (results s n) ((results s n).map (observe m))

theorem result_fields {s : Schema k} {t : Slot n k} :
    t ∈ results s n ↔
      ∃ fs, .region true fs ∈ s.args ∧ ∃ i : Fin n, ∃ f ∈ fs, t = .cell i f := by
  constructor
  · intro h
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp h
    cases a with
    | region writable fs =>
      cases writable with
      | false => contradiction
      | true =>
        obtain ⟨i,_,cell⟩ := List.mem_flatMap.mp mem
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp cell
        exact ⟨fs,ha,i,f,hf,rfl⟩
    | _ => contradiction
  · rintro ⟨fs,mem,i,f,hf,rfl⟩
    exact List.mem_flatMap.mpr ⟨.region true fs, mem, List.mem_flatMap.mpr
      ⟨i, by simp, List.mem_map.mpr ⟨f,hf,rfl⟩⟩⟩

theorem observation_fits (s : Schema k) (m : Store n k) :
    Fits (results s n) ((results s n).map (observe m)) := by
  have cells (ss : List (Slot n k)) (sub : ∀ t ∈ ss, t ∈ results s n) :
      Fits ss (ss.map (observe m)) := by
    induction ss with
    | nil => exact .nil
    | cons t ss ih =>
      obtain ⟨_,_,i,f,_,rfl⟩ := result_fields.mp (sub t (by simp))
      refine .cons ⟨?_,rfl⟩ (ih fun u hu => sub u (by simp [hu]))
      simpa [observe, Slot.width, Nat.pow_mul] using
        (BitVec.ofNat (8*f.width.bytes) (m i f.col)).isLt
  exact cells _ (fun _ h => h)

theorem output_length (s : Schema k) (m : Store n k) :
    (response s m).length = outputSize s n := encode_length (observation_fits s m)

theorem output_roundtrip (s : Schema k) (m : Store n k) :
    decode (results s n) (response s m) = some ((results s n).map (observe m)) :=
  decode_encode (observation_fits s m)

theorem output_refines (s : Schema k) (cmds : List (Cmd n k)) (m : Flat n k) :
    response s (rows (run cmds m)) = response s (model cmds (rows m)) := by
  rw [refines]

/-! Recover the rectangular physical store from the wire traversal. -/

def column (i : Fin n) : Slot n k → Option (Fin k)
  | .cell j f => if i = j then some f.col else none
  | _ => none

theorem region_row (i : Fin n) (fs : List (Field k)) :
    (region n fs).filterMap (column i) = fs.map Field.col := by
  have once (is : List (Fin n)) (fresh : is.Nodup) :
      (is.flatMap (fun j => fs.map (Slot.cell j))).filterMap (column i) =
        if i ∈ is then fs.map Field.col else [] := by
    induction is with
    | nil => simp
    | cons j is ih =>
      obtain ⟨head, tail⟩ := List.nodup_cons.mp fresh
      rw [List.flatMap_cons, List.filterMap_append, ih tail, List.filterMap_map]
      by_cases eq : i = j
      · subst j
        simp [column, Function.comp_def, head]
      · simp [column, Function.comp_def, eq]
  simpa [region] using once (List.finRange n) (List.nodup_finRange n)

/-- Filtering a region-major frame to any given row yields each physical
column exactly once, in ascending order. Scalars and indices are skipped. -/
theorem row_layout (s : Schema k) (i : Fin n) :
    (payload s n).filterMap (column i) = List.finRange k := by
  have layout (args : List (Arg k)) :
      (args.flatMap (inputs n)).filterMap (column i) = (args.flatMap Arg.fields).map Field.col := by
    induction args with
    | nil => rfl
    | cons a args ih =>
      rw [List.flatMap_cons, List.filterMap_append, ih, List.flatMap_cons, List.map_append]
      cases a with
      | region => rw [inputs, region_row, Arg.fields]
      | _ => rfl
  exact (layout s.args).trans s.layout

def install : List (Slot n k) → List Nat → Flat n k → Flat n k
  | .cell i f :: ss, x :: xs, m => install ss xs (put m i f.col x)
  | _ :: ss, _ :: xs, m => install ss xs m
  | _, _, m => m

theorem untouched {ss : List (Slot n k)} {i : Fin n} {c : Fin k}
    (unused : c ∉ ss.filterMap (column i)) (xs : List Nat) (m : Flat n k) :
    rows (install ss xs m) i c = rows m i c := by
  induction ss generalizing m xs with
  | nil => rfl
  | cons s ss ih =>
    have miss : c ∉ ss.filterMap (column i) := by
      intro h
      obtain ⟨t,mem,eq⟩ := List.mem_filterMap.mp h
      exact unused (List.mem_filterMap.mpr ⟨t, List.mem_cons_of_mem _ mem, eq⟩)
    cases xs with
    | nil => cases s <;> rfl
    | cons x xs =>
      cases s with
      | cell j f =>
        have diff : ¬(i = j ∧ c = f.col) := by
          rintro ⟨rfl, rfl⟩
          exact unused (List.mem_filterMap.mpr ⟨_, List.mem_cons_self, by simp [column]⟩)
        rw [install, ih miss, put_ok, write, ite_eq_right diff]
      | _ => exact ih miss xs m

theorem stored {ss : List (Slot n k)} {xs : List Nat}
    {i : Fin n} {f : Field k} {x : Nat} (unique : (ss.filterMap (column i)).Nodup)
    (here : (.cell i f, x) ∈ ss.zip xs) (m : Flat n k) :
    rows (install ss xs m) i f.col = x := by
  induction ss generalizing m xs with
  | nil => contradiction
  | cons s ss ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      rcases List.mem_cons.mp here with head | tail
      · cases head
        have absent : f.col ∉ ss.filterMap (column i) := by
          rw [List.filterMap_cons_some (show column i (.cell i f) = some f.col by simp [column]),
            List.nodup_cons] at unique
          exact unique.1
        rw [install, untouched absent, put_ok, write, ite_eq_left ⟨rfl,rfl⟩]
      · have rest : (ss.filterMap (column i)).Nodup := by
          rw [List.filterMap_cons] at unique
          cases h : column i s with
          | none => simpa [h] using unique
          | some c =>
            simp [h, List.nodup_cons] at unique
            exact unique.2
        cases s with
        | cell j field => exact ih rest tail (put m j field.col y)
        | _ => exact ih rest tail m

theorem input_cell (s : Schema k) {xs : List Nat}
    {i : Fin n} {f : Field k} {x : Nat} (here : (.cell i f, x) ∈ (payload s n).zip xs)
    (m : Flat n k) : rows (install (payload s n) xs m) i f.col = x :=
  stored (by rw [row_layout]; exact List.nodup_finRange _) here m

theorem input_complete {s : Schema k} {xs : List Nat} (fits : Fits (payload s n) xs)
    (i : Fin n) (c : Fin k) :
    ∃ f x, f.col = c ∧ (.cell i f, x) ∈ (payload s n).zip xs := by
  have lengths {ss : List (Slot n k)} {ys : List Nat} (h : Fits ss ys) :
      ss.length = ys.length := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  have found : c ∈ (payload s n).filterMap (column i) := by rw [row_layout]; simp
  obtain ⟨slot, atSlot, eq⟩ := List.mem_filterMap.mp found
  rw [← List.map_fst_zip (Nat.le_of_eq (lengths fits))] at atSlot
  obtain ⟨⟨a,x⟩, mem, rfl⟩ := List.mem_map.mp atSlot
  cases a with
  | cell j f =>
    simp [column] at eq
    obtain ⟨rfl, h⟩ := eq
    exact ⟨f, x, h, mem⟩
  | _ => contradiction

/-- No previous field in reused storage is observable after decoding. -/
theorem initial_rows {s : Schema k} {data : List Byte} {xs : List Nat}
    (ok : read s data = some (n,xs)) (m other : Flat n k) :
    rows (install (payload s n) xs m) = rows (install (payload s n) xs other) := by
  funext i c
  obtain ⟨_,_,rfl,here⟩ := input_complete (accepted ok).2.2.1 i c
  rw [input_cell s here, input_cell s here]

/-- Any schedule with the checked row semantics emits exactly the same
response, even if its input buffer had different contents before the call. -/
theorem same_response {s : Schema k} {data : List Byte} {xs : List Nat}
    (ok : read s data = some (n,xs)) (cmds : List (Cmd n k))
    (schedule : Flat n k → Flat n k)
    (refinement : ∀ m, rows (schedule m) = model cmds (rows m))
    (a b : Flat n k) :
    response s (rows (schedule (install (payload s n) xs a))) =
      response s (rows (run cmds (install (payload s n) xs b))) := by
  rw [refinement, initial_rows ok a b, output_refines]

theorem bad_position {s : Schema k} {data : List Byte}
    (count : n = value (data.take 4)) (before after : List (Slot n k))
    (atIndex : payload s n = before ++ .index :: after)
    (bad : n ≤ value ((data.drop (4 + size before)).take 4)) :
    read s data = none := by
  have wrong : decode (payload s n) (data.drop 4) = none := by
    rw [atIndex]
    exact index_error _ _ _ (by rw [List.drop_drop]; exact bad)
  rw [read]
  split
  · dsimp only
    rw [← count]
    simp [wrong]
  · rfl

theorem empty_response (s : Schema k) (m : Store 0 k) : response s m = [] := by
  have bound := results_length s 0
  rw [Nat.zero_mul] at bound
  have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bound)
  rw [response, empty]
  rfl

theorem accepted_size {s : Schema k} {data : List Byte} {xs : List Nat}
    (ok : read s data = some (n,xs)) (m : Store n k) :
    data.length ≤ 8388980 ∧ (response s m).length ≤ 8388608 := by
  obtain ⟨_,room,fits,exactData⟩ := accepted ok
  rw [← exactData, packet_length fits, output_length]
  exact ⟨input_bound s room, output_bound s room⟩

#print axioms little_length
#print axioms little_value
#print axioms value_little
#print axioms encode_length
#print axioms decode_encode
#print axioms encode_decode
#print axioms indices
#print axioms region_length
#print axioms columns
#print axioms fixed_le
#print axioms scalars
#print axioms payload_length
#print axioms results_length
#print axioms size_le
#print axioms input_bound
#print axioms output_bound
#print axioms header
#print axioms packet_length
#print axioms count_fits
#print axioms packet_roundtrip
#print axioms accepted
#print axioms length_error
#print axioms truncated
#print axioms excess
#print axioms over_budget
#print axioms invalid_index
#print axioms index_error
#print axioms rejected_unchanged
#print axioms validated
#print axioms result_fields
#print axioms observation_fits
#print axioms output_length
#print axioms output_roundtrip
#print axioms output_refines
#print axioms region_row
#print axioms row_layout
#print axioms untouched
#print axioms stored
#print axioms input_cell
#print axioms input_complete
#print axioms initial_rows
#print axioms same_response
#print axioms bad_position
#print axioms empty_response
#print axioms accepted_size

end Sator.IndexedBytes
