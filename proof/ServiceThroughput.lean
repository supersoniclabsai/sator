import ServiceAdmission

/-! Direct claims, bounded admission between reads, byte spans and typed slots. -/
namespace Sator.ServiceThroughput

open ServiceAdmission

/-- The next accepted socket can be claimed immediately only in the idle case. -/
def advance (q : Queue) : Queue := ⟨q.claimed + 1, q.next + 1, []⟩

theorem direct_claim {q : Queue} (h : Valid q 32) (idle : q.waiting = []) :
    (push 32 q).bind take = some (q.next, advance q) ∧
    q.next = q.claimed ∧ Valid (advance q) 32 := by
  have id : q.next = q.claimed := by simpa [idle] using h.2.1
  refine ⟨?_, id, ?_⟩
  · simp [push, take, idle, advance]
  · simp [Valid, advance, id]

/-- A finite prefix of the available accepts. Stop on the first full queue. -/
def poll : Nat → Queue → Queue
  | 0, q => q
  | n + 1, q =>
    match push 32 q with
    | none => q
    | some t => poll n t

theorem poll_valid (n : Nat) {q : Queue} (h : Valid q 32) :
    Valid (poll n q) 32 ∧ (poll n q).claimed = q.claimed ∧
    (poll n q).next ≤ q.next + n ∧ ∃ extra, (poll n q).waiting = q.waiting ++ extra := by
  induction n generalizing q with
  | zero => exact ⟨h, rfl, Nat.le_refl _, [], (List.append_nil _).symm⟩
  | succ n ih =>
    rw [poll]
    cases p : push 32 q with
    | none => exact ⟨h, rfl, Nat.le_add_right _ _, [], (List.append_nil _).symm⟩
    | some t =>
      obtain ⟨valid, waiting, claim, next⟩ := enqueue h p
      obtain ⟨post, same, steps, tail, append⟩ := ih valid
      refine ⟨post, same.trans claim, ?_, q.next :: tail, ?_⟩
      · change (poll n t).next ≤ q.next + (n + 1)
        omega
      · simp [append, waiting]

theorem no_overtake {q : Queue} (h : Valid q 32) (n : Nat) {id : Nat} {xs : List Nat}
    (pending : q.waiting = id :: xs) :
    ∃ t, take (poll n q) = some (id, t) ∧ Valid t 32 ∧ id = q.claimed := by
  obtain ⟨good, same, _, rest, endAt⟩ := poll_valid n h
  have pop : take (poll n q) =
      some (id, {poll n q with claimed := (poll n q).claimed + 1, waiting := xs ++ rest}) := by
    simp [take, endAt, pending]
  obtain ⟨ok, first, _⟩ := dequeue good pop
  exact ⟨_, pop, ok, first.trans same⟩

theorem refuse_only_new {q : Queue} (h : Valid q 32) (filled : q.waiting.length = 32)
    (n : Nat) : push 32 q = none ∧ poll n q = q := by
  have refuse := (full h).mpr filled
  refine ⟨refuse, ?_⟩
  cases n <;> simp [poll, refuse]

theorem bounded_turn {q : Queue} (h : Valid q 32) (available : Nat) :
    let attempts := min available 33
    let after := poll attempts q
    attempts ≤ 33 ∧ after.next ≤ q.next + 33 ∧ after.waiting.length + 2 ≤ 34 := by
  have budget := Nat.min_le_right available 33
  obtain ⟨valid, _, work, _⟩ := poll_valid (min available 33) h
  exact ⟨budget, Nat.le_trans work (Nat.add_le_add_left budget _),
    Nat.add_le_add_right valid.2.2 2⟩

theorem deadline_includes_wait {accepted claimed now : Nat}
    (ordered : accepted ≤ claimed) (live : claimed ≤ now) :
    (now - accepted < 5000 ↔ (claimed - accepted) + (now - claimed) < 5000) ∧
    (5000 ≤ claimed - accepted → 5000 ≤ now - accepted) := by omega

/-- A new delimiter can start up to three bytes before the read boundary. -/
theorem restart {prior total start : Nat} (fresh : prior < start + 4)
    (complete : start + 4 ≤ total) :
    prior - 3 ≤ start ∧ start + 4 ≤ total := by omega

abbrev Bytes := List UInt8

theorem exact_body (initial rest stale : Bytes) (declared : Nat)
    (complete : initial.length + rest.length = declared) :
    ((initial ++ rest) ++ stale).take declared = initial ++ rest := by
  rw [← complete, ← List.length_append, List.take_left]

theorem shared_span (head initial rest stale : Bytes) (declared : Nat)
    (complete : initial.length + rest.length = declared) :
    let data := head ++ ((initial ++ rest) ++ stale)
    data.take head.length = head ∧ (data.drop head.length).take declared = initial ++ rest := by
  refine ⟨List.take_left, ?_⟩
  simp only [List.drop_left]
  exact exact_body _ _ _ _ complete

theorem tail_fits {boundary received length : Nat} (head : boundary ≤ 8192)
    (legal : received ≤ length) (fits : length ≤ 8192 - boundary) :
    boundary + received ≤ boundary + length ∧ boundary + length ≤ 8192 ∧
    received + (length - received) = length := by omega

/-- The fallback handles percent escapes. Ordinary bytes pass through unchanged. -/
def decode (escape : UInt8 → Bytes → Nat → Option Bytes) : Nat → Bytes → Option Bytes
  | _, [] => some []
  | 0, _ :: _ => none
  | limit + 1, byte :: rest =>
    if byte = 37 ∨ byte = 43 then escape byte rest limit
    else (decode escape limit rest).map (byte :: ·)

theorem borrow_plain (escape : UInt8 → Bytes → Nat → Option Bytes)
    (bytes : Bytes) (limit : Nat) (plain : ∀ b ∈ bytes, b ≠ 37 ∧ b ≠ 43) :
    decode escape limit bytes = if bytes.length ≤ limit then some bytes else none := by
  induction bytes generalizing limit with
  | nil => simp [decode]
  | cons byte rest ih =>
    obtain ⟨percent, plus⟩ := plain byte (by simp)
    have clean : ∀ b ∈ rest, b ≠ 37 ∧ b ≠ 43 := fun b h => plain b (by simp [h])
    cases limit with
    | zero => simp [decode]
    | succ n =>
      rw [decode, ite_eq_right (not_or.mpr ⟨percent, plus⟩), ih n clean]
      split <;> simp_all

abbrev Mask := BitVec 64

def slot (i : Nat) : Mask := (1#64) <<< i

def required (arity : Nat) : Mask :=
  if arity = 64 then BitVec.allOnes 64 else BitVec.ofNat 64 (2^arity - 1)

theorem slot_bits {i j : Nat} (small : i < 64) (test : j < 64) :
    (slot i).getLsbD j = decide (i = j) := by
  simp only [slot, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  by_cases eq : i = j
  · subst j
    simp [small]
  · by_cases below : j < i
    · simp [below, eq]
    · have notzero : j - i ≠ 0 := by omega
      simp [notzero, eq]

theorem repeated {seen : Mask} {i : Nat} (small : i < 64) :
    seen &&& slot i = 0 ↔ seen.getLsbD i = false := by
  constructor
  · intro h
    have bit := congrArg (fun w : Mask => w.getLsbD i) h
    simpa [BitVec.getLsbD_and, slot_bits small small] using bit
  · intro fresh
    apply BitVec.eq_of_getLsbD_eq
    intro j test
    by_cases eq : i = j
    · subst j
      simp [BitVec.getLsbD_and, fresh]
    · simp [BitVec.getLsbD_and, slot_bits small test, eq]

theorem mark {seen : Mask} {i j : Nat} (small : i < 64) (test : j < 64) :
    (seen ||| slot i).getLsbD j = true ↔ seen.getLsbD j = true ∨ i = j := by
  simp [BitVec.getLsbD_or, slot_bits small test]

theorem required_bit {arity i : Nat} (test : i < 64) :
    (required arity).getLsbD i = decide (i < arity) := by
  unfold required
  split
  · subst arity
    exact BitVec.getLsbD_allOnes
  · rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [test]

theorem complete (seen : Mask) (arity : Nat) :
    seen = required arity ↔ ∀ i < 64, seen.getLsbD i = decide (i < arity) := by
  constructor
  · rintro rfl i test
    exact required_bit test
  · intro bits
    exact BitVec.eq_of_getLsbD_eq (fun i h => (bits i h).trans (required_bit h).symm)

theorem legal_shift {arity i : Nat} (width : arity ≤ 64) (inside : i < arity) :
    i < 64 ∧ (arity = 64 ∨ arity < 64) := by omega

#print axioms direct_claim
#print axioms poll_valid
#print axioms no_overtake
#print axioms refuse_only_new
#print axioms bounded_turn
#print axioms deadline_includes_wait
#print axioms restart
#print axioms exact_body
#print axioms shared_span
#print axioms tail_fits
#print axioms borrow_plain
#print axioms slot_bits
#print axioms repeated
#print axioms mark
#print axioms required_bit
#print axioms complete
#print axioms legal_shift

namespace SocketMode

inductive Mode where
  | nonblocking
  | timed
  | failed

def switchToTimed (nonblockingCleared readTimeout writeTimeout : Bool) : Mode :=
  if nonblockingCleared && readTimeout && writeTimeout then .timed else .failed

theorem bounded_fallback (a b c : Bool) :
    switchToTimed a b c = .timed ↔ a = true ∧ b = true ∧ c = true := by
  cases a <;> cases b <;> cases c <;> simp [switchToTimed]

theorem retry_bytes (packet : List UInt8) (n : Nat) :
    packet.take n ++ packet.drop n = packet := List.take_append_drop n packet

theorem retry_offset {packet : List UInt8} {n : Nat} (ok : n ≤ packet.length) :
    (packet.take n).length = n ∧ (packet.drop n).length = packet.length - n := by
  simp [Nat.min_eq_left ok]

theorem failed_read_preserves_prefix (received : List UInt8) : received ++ [] = received :=
  List.append_nil _

theorem elapsed_retry {start attempted now : Nat}
    (earlier : start ≤ attempted) (later : attempted ≤ now)
    (valid : now - start < 5000) :
    attempted - start < 5000 ∧ now - attempted < 5000 := by omega

#print axioms bounded_fallback
#print axioms retry_bytes
#print axioms retry_offset
#print axioms failed_read_preserves_prefix
#print axioms elapsed_retry

end SocketMode

namespace Dispatch

variable {α β : Type} [DecidableEq α]

def hit (key : α) : List (α × β) → Option β
  | [] => none
  | (name,value) :: tail => if name = key then some value else hit key tail

theorem checked_key {good : α → Prop} {items : List (α × β)}
    (valid : ∀ item ∈ items, good item.1) {key : α} {value : β}
    (found : hit key items = some value) : good key := by
  induction items with
  | nil => contradiction
  | cons item rest ih =>
    obtain ⟨name,v⟩ := item
    rw [hit] at found
    split at found
    · subst key
      exact valid (name,v) (by simp)
    · exact ih (fun p h => valid p (by simp [h])) found

def jump (key : α) (items : List (α × β)) (index : Option (α × β)) : Option β :=
  match index with
  | none => hit key items
  | some (name,v) => if name = key then some v else hit key items

theorem jump_exact (key : α) (items : List (α × β)) (index : Option (α × β))
    (first : ∀ name value, index = some (name, value) → hit name items = some value) :
    jump key items index = hit key items := by
  cases index with
  | none => rfl
  | some item =>
    obtain ⟨name,value⟩ := item
    rw [jump]
    split
    · subst key
      exact (first _ _ rfl).symm
    · rfl

def decodeAfterMiss (decode : α → Option α) (read : α → Option β) (input : α) :=
  match read input with
  | none => (decode input).bind read
  | some value => some value

omit [DecidableEq α] in
theorem direct_raw (decode : α → Option α) (read : α → Option β)
    (unchanged : ∀ raw result, read raw = some result → decode raw = some raw) (raw : α) :
    decodeAfterMiss decode read raw = (decode raw).bind read := by
  unfold decodeAfterMiss
  cases h : read raw with
  | none => rfl
  | some value => simp [unchanged _ _ h,h]

theorem fresh_output (old next : List UInt8) :
    old.take 0 ++ next = next := by simp

#print axioms checked_key
#print axioms jump_exact
#print axioms direct_raw
#print axioms fresh_output

end Dispatch

end Sator.ServiceThroughput
