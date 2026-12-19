import Object
import Bytes

/-! x86-64 object wrappers around a closed leaf. All positions are byte
    offsets from the frame base. The ABI fixes register order. -/
namespace Sator.Leaf
open Core Target

inductive Abi where
  | sysv | win
  deriving DecidableEq

def registers : Abi → List Nat
  | .sysv => [7,6,2,1,8,9]
  | .win => [1,2,8,9]

def skip : Abi → Nat
  | .sysv => 8
  | .win => 40

def reservation (_abi : Abi) (slots : Nat) : Nat :=
  Object.frame (max 1 slots) + 8

theorem space (abi : Abi) (n : Nat) (h : n ≤ 1008) :
    4*n ≤ reservation abi n ∧ reservation abi n < 4096 ∧
    reservation abi n % 16 = 8 := by
  have hs := Object.frame_ok (max 1 n) (by omega)
  unfold reservation
  omega

def stackOffset (abi : Abi) (slots i : Nat) :=
  reservation abi slots + skip abi + 8 * (i - (registers abi).length)

theorem outside (abi : Abi) (slots i j : Nat) (ok : slots ≤ 1008) (h : j < slots) :
    4*j+3 < stackOffset abi slots i := by
  have := space abi slots ok
  unfold stackOffset
  omega

theorem input_bound (abi : Abi) {slots i : Nat} (ok : slots ≤ 1008) (h : i < slots) :
    stackOffset abi slots i + 3 < 2^31 := by
  have := space abi slots ok
  have small : skip abi ≤ 40 := by cases abi <;> decide
  unfold stackOffset
  omega

theorem separation (abi : Abi) {slots i j : Nat} (hi : (registers abi).length ≤ i) (ne : i < j) :
    stackOffset abi slots i + 3 < stackOffset abi slots j := by
  unfold stackOffset; omega

theorem untouched (abi : Abi) :
    (registers abi).Nodup ∧ 0 ∉ registers abi ∧ 4 ∉ registers abi := by cases abi <;> decide

def incoming (abi : Abi) (slots : Nat) (regs stack : Env) (i : Nat) :=
  match (registers abi)[i]? with
  | some r => regs r
  | none => stack (stackOffset abi slots i)

def placed (abi : Abi) (slots : Nat) (regs stack : Env) (ts : List Ty) : Env :=
  fun i => match ts[i]? with
    | none => stack (4*i)
    | some t => Interop.normalize t (incoming abi slots regs stack i)

theorem typed (abi : Abi) (slots : Nat) (regs stack : Env) (ts : List Ty) :
    Models (CAbi.context ts) (placed abi slots regs stack ts) := by
  intro i t h
  unfold CAbi.context at h
  rw [placed, h]
  exact Interop.normalize_well ..

theorem valid_args (abi : Abi) (slots : Nat) (regs stack : Env) (ts : List Ty)
    (h : Models (CAbi.context ts) (incoming abi slots regs stack)) (i : Nat) (t : Ty)
    (inBounds : ts[i]? = some t) :
    placed abi slots regs stack ts i = incoming abi slots regs stack i := by
  rw [placed, inBounds]
  exact Interop.normalize_preserves (h i t inBounds)

theorem unwind (abi : Abi) {slots sp : Nat} (spaceOk : reservation abi slots ≤ sp)
    (entry : sp % 16 = 8) (ok : slots ≤ 1008) :
    let base := sp - reservation abi slots
    base % 16 = 0 ∧ base + reservation abi slots = sp ∧
    (reservation abi slots / 8)*8 = reservation abi slots := by
  have := space abi slots ok
  dsimp; omega

/-- Cached accumulator eliminates only the first load of a binary operation.
    A final load makes the return register observable. -/
def emitBody : List Inst → Nat → Nat → Option Nat → List X
  | [], _, r, cached => if cached = some r then [] else [.load r]
  | i :: tail, n, r, cached =>
    (match i with
      | .binary op a b => if cached = some a then [.alu op b] else xcode i
      | _ => xcode i) ++ .store n :: emitBody tail (n+1) r (some n)

def cache (s : CPU) (c : Option Nat) := ∀ i, c = some i → s.eax = s.mem i

theorem observe (code : List Inst) (n r : Nat) (s : CPU) (c : Option Nat)
    (h : cache s c) (cf : code.all localInst) :
    ((emitBody code n r c).foldl machine s).eax = execute Bytes.zero code n s.mem r := by
  induction code generalizing n s c with
  | nil =>
    rw [emitBody]
    split
    · exact h _ (by assumption)
    · rfl
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at cf
    let body := match i with
      | .binary op a b => if c = some a then [X.alu op b] else xcode i
      | _ => xcode i
    have step : (body.foldl machine s).eax = run Bytes.zero s.mem i ∧
        (body.foldl machine s).mem = s.mem := by
      cases i with
      | call => cases cf.1
      | binary op a b =>
        by_cases eq : c = some a
        · simp [body, eq, machine, run, h a eq]
        · simp [body, eq, machine, run, xcode]
      | _ => simp [body, xcode, run, machine]
    change ((body ++ .store n :: emitBody rest (n+1) r (some n)).foldl machine s).eax = _
    rw [List.foldl_append, List.foldl_cons, ih _ _ _ _ cf.2, execute]
    · simp only [machine, step.1, step.2]
    · intro j eq
      cases eq
      simp [machine,put]

theorem bytes_result (code : List Inst) (n r : Nat) (s : CPU) (suffix : List Nat)
    (cf : code.all localInst)
    (fits : ∀ x ∈ emitBody code n r none, X86.fits x) :
    (X86.runBytes (emitBody code n r none).length
      ((emitBody code n r none).flatMap X86.encode ++ suffix) s).map
      (fun p => (Bytes.encode p.1.eax,p.2)) =
    some (Bytes.encode (execute Bytes.zero code n s.mem r), suffix) := by
  rw [X86.runs _ _ _ fits]
  simp only [Option.map_some, observe code n r s none (by simp [cache]) cf]

#print axioms space
#print axioms outside
#print axioms separation
#print axioms valid_args
#print axioms unwind
#print axioms observe
#print axioms bytes_result
end Sator.Leaf
