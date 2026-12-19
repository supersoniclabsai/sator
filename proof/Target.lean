import Core

/-!
Straight-line target semantics. We reason about post-link code, with no
abstract calls left. Memory is indexed by word number, bounded separately.
-/
namespace Sator.Target
open Core

def localInst : Inst → Bool
  | .call .. => false
  | _ => true

/-- The operand stack fragment used by the Wasm backend. -/
inductive Instr where
  | const (w : W)
  | get (i : Nat)
  | set (i : Nat)
  | alu (op : Op)
  | select

abbrev Stack := List W

def step (ρ : Env) (s : Stack) : Instr → Option (Env × Stack)
  | .const w => some (ρ, w :: s)
  | .get i => some (ρ, ρ i :: s)
  | .set i => match s with
    | a :: rest => some (put ρ i a, rest)
    | _ => none
  | .alu op => match s with
    | b :: a :: rest => some (ρ, op.eval a b :: rest)
    | _ => none
  | .select => match s with
    | c :: no :: yes :: rest => some (ρ, (if c = 0 then no else yes) :: rest)
    | _ => none

def stackRun : List Instr → Env → Stack → Option (Env × Stack)
  | [], ρ, s => some (ρ, s)
  | i :: is, ρ, s => do
    let (ρ', s') ← step ρ s i
    stackRun is ρ' s'

def stackCode : Inst → List Instr
  | .word x => [.const x]
  | .boolean x => [.const (bit x)]
  | .binary op a b => [.get a, .get b, .alu op]
  | .select c a b => [.get a, .get b, .get c, .select]
  | .call .. => []

def emitStack : List Inst → Nat → List Instr
  | [], _ => []
  | i :: rest, n => stackCode i ++ (.set n :: emitStack rest (n+1))

theorem mux_bool {c y n : W} (h : Well .bit c) :
    (if c = 0 then n else y) = (if c = 1 then y else n) := by
  rcases h with rfl | rfl <;> simp

theorem stack_one (i : Inst) (extra : List Instr) (s : Stack) (n : Nat)
    {Γ : Ctx} {ρ : Env} {S : Signatures} (F : Calls)
    (m : Models Γ ρ) (loc : localInst i) {u : Ty} (h : infer S Γ i = some u) :
    stackRun (stackCode i ++ .set n :: extra) ρ s =
    stackRun extra (put ρ n (run F ρ i)) s := by
  cases i with
  | call => contradiction
  | select c a b =>
    simp only [infer] at h
    split at h
    · rename_i hg
      rcases m c .bit hg.1 with hc | hc <;> simp [stackCode, stackRun, step, run, hc]
    · contradiction
  | _ => rfl

theorem stack_correct (code : List Inst) (s : Stack)
    {n : Nat} {Γ Δ : Ctx} {ρ : Env} {S : Signatures} {F : Calls}
    (cf : code.all localInst) (sf : Realizes S F) (m : Models Γ ρ)
    (h : check S code n Γ = some Δ) :
    stackRun (emitStack code n) ρ s = some (execute F code n ρ, s) := by
  induction code generalizing n Γ ρ with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at cf
    cases ok : infer S Γ i with
    | none => simp [check, ok] at h
    | some t =>
      rw [emitStack, stack_one i _ _ _ F m cf.1 ok, execute]
      apply ih cf.2 (Γ := put Γ n (some t)) _ (by simpa [check, ok] using h)
      exact check_sound sf [i] m (by simp [check, ok])

/-- A combinational netlist. A Boolean output is a one-bit wire embedded
    in a word. Its upper bits are zero when read at word width. -/
inductive Gate where
  | const (x : W)
  | bin (o : Op) (a b : Nat)
  | mux (c a b : Nat)

def gate : Inst → Gate
  | .word w => .const w
  | .boolean b => .const (bit b)
  | .binary o a b => .bin o a b
  | .select c a b => .mux c a b
  | .call .. => .const 0

def comb : List Gate → Nat → Env → Env
  | [], _, ρ => ρ
  | g :: gs, n, ρ =>
    let out := match g with
      | .const x => x
      | .bin op a b => op.eval (ρ a) (ρ b)
      | .mux c a b => if ρ c = 1 then ρ a else ρ b
    comb gs (n+1) (put ρ n out)

theorem comb_correct (code : List Inst) (n : Nat) (ρ : Env) (F : Calls)
    (cf : code.all localInst) :
    comb (code.map gate) n ρ = execute F code n ρ := by
  induction code generalizing n ρ with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at cf
    cases i <;> first | exact ih _ _ cf.2 | cases cf.1

/-- The accumulator fragment uses 32-bit loads/stores. Compare and
    zero-extended SETcc are one macro. Flag state dies at each macro. -/
inductive X where
  | imm (x : W)
  | load (i : Nat)
  | store (i : Nat)
  | alu (o : Op) (i : Nat)
  | cmpOne (i : Nat)
  | ifNe (i : Nat)

structure CPU where
  mem : Env
  eax : W
  zf : Bool

def machine (s : CPU) : X → CPU
  | .imm x => {s with eax := x}
  | .load i => {s with eax := s.mem i}
  | .store i => {s with mem := put s.mem i s.eax}
  | .alu op i => {s with eax := op.eval s.eax (s.mem i), zf := false}
  | .cmpOne i => {s with zf := s.mem i == 1}
  | .ifNe i => {s with eax := if s.zf then s.eax else s.mem i}

def xcode : Inst → List X
  | .word w => [.imm w]
  | .boolean b => [.imm (bit b)]
  | .binary op a b => [.load a, .alu op b]
  | .select c a b => [.cmpOne c, .load a, .ifNe b]
  | .call .. => []

def emitX : List Inst → Nat → List X
  | [], _ => []
  | i :: rest, n => xcode i ++ .store n :: emitX rest (n+1)

theorem x_one (i : Inst) (n : Nat) (s : CPU) (F : Calls) (h : localInst i) :
    ((xcode i ++ [X.store n]).foldl machine s).mem =
      put s.mem n (run F s.mem i) := by
  cases i <;> simp_all [localInst, xcode, machine, run]

theorem x_correct (code : List Inst) (n : Nat) (s : CPU) (F : Calls)
    (cf : code.all localInst) :
    ((emitX code n).foldl machine s).mem = execute F code n s.mem := by
  induction code generalizing n s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at cf
    rw [emitX, ← List.singleton_append, ← List.append_assoc, List.foldl_append,
      ih _ _ cf.2, x_one _ _ _ F cf.1, execute]

/-- Eliminate an immediately redundant reload while preserving the entire state. -/
theorem forward_load (s : CPU) (n : Nat) (tail : List X) :
    (X.store n :: .load n :: tail).foldl machine s =
    (X.store n :: tail).foldl machine s := by
  simp [machine, put]

theorem frame_slot (i count : Nat) (h : i < count) (limit : 4 * count ≤ 2147483647) :
    4 * i + 3 < 4 * count ∧ 4 * i + 3 < 2147483648 := by omega

theorem frame_disjoint (i j : Nat) (h : i < j) : 4 * i + 3 < 4 * j := by omega

#print axioms stack_correct
#print axioms comb_correct
#print axioms x_correct
#print axioms forward_load
#print axioms frame_slot
end Sator.Target
