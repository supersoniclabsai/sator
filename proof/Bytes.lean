import X86
import Batch
import MirCore

/-! Equality of result bytes across the checked word fragment.
    An arbitrary environment can contain junk outside the input context.
    A single target's instruction or object bytes are a distinct question. -/
namespace Sator.Bytes
open Core Target

abbrev Data := List Nat
def encode (v : W) : Data := X86.le v.toNat
def decode (bs : Data) : W := BitVec.ofNat 32 (X86.read bs)

theorem width (v : W) : (encode v).length = 4 := rfl

theorem bounded (v : W) (b : Nat) (h : b ∈ encode v) : b < 256 :=
  X86.bytes_bound v.toNat b h

theorem roundtrip (v : W) (suffix : Data) : decode (encode v ++ suffix) = v := by
  rw [decode, encode, X86.read_le _ _ v.isLt, BitVec.ofNat_toNat]
  simp

theorem injective (a b : W) : encode a = encode b ↔ a = b := by
  constructor
  · intro h
    rw [← roundtrip a [], h, roundtrip]
  · exact congrArg encode

def stream (ws : List W) : Data := ws.flatMap encode

theorem size (ws : List W) : (stream ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change (encode x ++ stream xs).length = 4 * (x :: xs).length
    rw [List.length_append, width, ih, List.length_cons]
    omega

theorem stream_injective (xs ys : List W) : stream xs = stream ys ↔ xs = ys := by
  constructor
  · induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => simp
      | cons y ys => intro h; have := congrArg List.length h; rw [size, size] at this; simp at this
    | cons x xs ih =>
      cases ys with
      | nil => intro h; have := congrArg List.length h; rw [size, size] at this; simp at this
      | cons y ys =>
        intro h
        change encode x ++ stream xs = encode y ++ stream ys at h
        have same := congrArg decode h
        rw [roundtrip, roundtrip] at same
        subst y
        exact congrArg (List.cons x) (ih _ (List.append_cancel_left h))
  · exact congrArg stream

abbrev empty : Signatures := fun _ => none
abbrev zero : Calls := fun _ _ => 0

theorem closed : Realizes empty zero := by
  intro _ _ _ _ h
  contradiction

theorem local_code {code : List Inst} {n : Nat} {Γ Δ : Ctx}
    (ok : check empty code n Γ = some Δ) : code.all localInst := by
  induction code generalizing n Γ with
  | nil => rfl
  | cons i rest ih =>
    cases info : infer empty Γ i with
    | none => simp [check, info] at ok
    | some t =>
      have no : localInst i := by
        cases i <;> first | rfl | simp [infer, empty] at info
      rw [List.all_cons, no, Bool.true_and]
      exact ih (n:=n+1) (Γ:=put Γ n (some t)) (by simpa [check, info] using ok)

def reduced (code : List Inst) (n r : Nat) (ρ : Env) : Option Data := do
  let net ← Mir.schedule r code n
  let (v, _) ← net.run (Mir.supply ρ net.demand)
  return encode v

def stack (code : List Inst) (n r : Nat) (ρ : Env) : Option Data :=
  (stackRun (emitStack code n) ρ []).map fun v => encode (v.1 r)

def hardware (code : List Inst) (n r : Nat) (ρ : Env) : Data :=
  encode (comb (code.map gate) n ρ r)

def native (code : List Inst) (n r : Nat) (s : CPU) : Option Data :=
  ((X86.runBytes (emitX code n).length ((emitX code n).flatMap X86.encode) s).map
    (fun p => p.1.mem)).map (fun m => encode (m r))

def gpu (code : List Inst) (n r count lane : Nat) (data old : Nat → W) : Data :=
  encode (Batch.launch code n r count data old lane)

/-- Every checked input, every in-bounds lane, arbitrary initial scratch
    values and flags. These are operational models at the typed boundary. -/
theorem agreement (code : List Inst) (n r : Nat) (s : CPU) (count lane : Nat)
    (data old : Nat → W) {Γ Δ : Ctx} {out : Ty}
    (typed : Models Γ s.mem) (ok : check empty code n Γ = some Δ)
    (ret : Δ r = some out) (frame : ∀ x ∈ emitX code n, X86.fits x)
    (inRange : lane < count) (input : Batch.column data count lane = s.mem) :
    let answer := encode (execute zero code n s.mem r)
    reduced code n r s.mem = some answer ∧
    stack code n r s.mem = some answer ∧
    hardware code n r s.mem = answer ∧
    native code n r s = some answer ∧
    gpu code n r count lane data old = answer := by
  have cf := local_code ok
  obtain ⟨net, h, done, _⟩ := Mir.checked_reduction code r n s.mem zero typed ok ret
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [reduced, h, done]
  · rw [stack, stack_correct code [] cf closed typed ok]; rfl
  · rw [hardware, comb_correct code n s.mem zero cf]
  · rw [native, X86.decoded_result code s n zero cf frame]; rfl
  · unfold gpu Batch.launch
    rw [ite_eq_left inRange, input]

/-- Failures remain observable. In particular, absence of a result can
    never establish agreement with a successful all-zero word. -/
theorem status (a b : Option W) : a.map encode = b.map encode ↔ a = b := by
  cases a <;> cases b <;> simp [injective]

def isNaN (w : W) : Prop := w.toNat % (2^31) > 0x7f800000

def canonical (w : W) : W :=
  if w.toNat % (2^31) > 0x7f800000 then 0x7fc00000 else w

theorem preserve_numeric {w : W} (finiteOrInf : ¬ isNaN w) : canonical w = w := by
  unfold isNaN at finiteOrInf
  simp [canonical, finiteOrInf]

theorem nan_bytes {x y : W} (a : isNaN x) (b : isNaN y) :
    encode (canonical x) = encode (canonical y) := by
  unfold isNaN at a b
  simp [canonical, a, b]

theorem idempotent (w : W) : canonical (canonical w) = canonical w := by
  unfold canonical
  split
  · decide
  · rfl

theorem negative_zero_distinct :
    encode (canonical 0) ≠ encode (canonical 0x80000000) := by decide

theorem total_minmax {α : Type} (nan : α → Bool) (better : α → α → Bool)
    (x y : α) (valid : nan x = false) (tied : better x y = true) :
    (if nan x then y else if nan y || better x y then x else y) = x := by
  simp [valid, tied]

#print axioms roundtrip
#print axioms stream_injective
#print axioms agreement
#print axioms status
#print axioms nan_bytes
#print axioms idempotent
#print axioms negative_zero_distinct
end Sator.Bytes
