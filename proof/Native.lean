import RegisterMachine
import Certificate

/-! Per-method validation of the native scalar payload. Register programs
    must decode from the actual bytes. The accumulator has a separate
    encoder/decoder round-trip proof. Both modes use the same wrappers. -/
namespace Sator.Native
open Core Target Laws Certificate

inductive Plan where
  | stack
  | registers (hints : List RegisterBytes.Hint)

def gate (ops : RegisterBytes.Operations) (ρ : Env) : Inst → W
  | .binary o a b => ops.binary o (ρ a) (ρ b)
  | .select c a b => ops.select (ρ c) (ρ a) (ρ b)
  | i => Core.run Bytes.zero ρ i

def schedule (ops : RegisterBytes.Operations) : List Inst → Nat → Env → Env
  | [], _, ρ => ρ
  | i::is, n, ρ => schedule ops is (n+1) (put ρ n (gate ops ρ i))

theorem standard_schedule (is : List Inst) (n : Nat) (ρ : Env) :
    schedule RegisterBytes.standard is n ρ = execute Bytes.zero is n ρ := by
  induction is generalizing n ρ with
  | nil => rfl
  | cons i is ih =>
    rw [schedule,execute,ih]
    cases i <;> rfl

def Certified (plan : Plan) (b : Body) (raw : List Nat) : Prop :=
  match plan with
  | .stack => machineBytes b = raw
  | .registers hs =>
    ∀ ops args initial, RegisterBytes.eval (some ops) hs b.arity (b.arity + b.code.length) raw args initial =
      some (schedule ops b.code b.arity args b.output)

/-- Consume a bounded, complete register body, or the fixed instruction
    count on the accumulator path. Execution makes no use of proof hints. -/
def run (plan : Plan) (b : Body) (size : Nat) (initial : RegisterBytes.Initial)
    (stream : List Nat) (s : CPU) : Option (Bytes.Data × List Nat) :=
  match plan with
  | .stack =>
    (X86.runBytes (instructions b).length stream s).map (fun p => (Bytes.encode p.1.eax,p.2))
  | .registers _ =>
    (RegisterBytes.eval none [] b.arity (b.arity + b.code.length) (stream.take size) s.mem initial).map
      (fun word => (Bytes.encode word,stream.drop size))

def observe (plan : Plan) (b : Body) (raw : List Nat) (initial : RegisterBytes.Initial)
    (tail : List Nat) (s : CPU) :=
  run plan b raw.length initial (raw ++ tail) s

theorem observed {types : List Ty} {out : Ty} {source target : Body}
    {plan : Plan} {raw : List Nat} (h : Valid types out source target)
    (code : Certified plan target raw) (initial : RegisterBytes.Initial)
    (tail : List Nat) (s : CPU) (valid : Models (CAbi.context types) s.mem) :
    observe plan target raw initial tail s = some (Bytes.encode (result source s.mem),tail) := by
  rw [h.preserved _ valid]
  cases plan with
  | stack =>
    change machineBytes target = raw at code
    subst raw
    obtain ⟨n,Δ,ok,ret⟩ := evidence h.transformed
    have frame := h.frame
    simp only [ready, instructions, Bool.and_eq_true, n] at frame
    simp only [observe, run, machineBytes, instructions, result, n]
    exact Leaf.bytes_result _ _ _ _ _ (Bytes.local_code ok) (fits frame.2)
  | registers hs =>
    simp only [observe, run, List.take_left, List.drop_left]
    rw [← RegisterBytes.no_trusted_hints hs, code RegisterBytes.standard s.mem initial, standard_schedule]
    rfl

theorem same {types : List Ty} {out : Ty} {source target : Body}
    {plan : Plan} {raw : List Nat} (h : Valid types out source target)
    (code : Certified plan target raw) (initial : RegisterBytes.Initial) :
    Agreement types out source target (observe plan target raw initial) :=
  with_native (correct h rfl) (observed h code initial)

def wrapped (abi : Leaf.Abi) (types : List Ty) (b : Body) (raw : List Nat) :=
  Containers.text abi types (types.length + b.code.length) raw

def Object (abi : Leaf.Abi) (types : List Ty) (source target : Body)
    (plan : Plan) (size : Nat) (text : List Nat) : Prop :=
  ∀ initial tail s, Models (CAbi.context types) s.mem →
    let slots := types.length + target.code.length
    run plan target size initial
      ((text ++ tail).drop (Containers.start abi types slots).length) s =
      some (Bytes.encode (result source s.mem), Containers.finish abi slots ++ tail)

theorem object {types : List Ty} {out : Ty} {source target : Body}
    {abi : Leaf.Abi} {plan : Plan} {raw text : List Nat}
    (h : Valid types out source target) (code : Certified plan target raw)
    (layout : wrapped abi types target raw = text) :
    Object abi types source target plan raw.length text := by
  subst text
  intro initial tail s valid
  dsimp only [wrapped]
  rw [Containers.payload]
  exact observed h code initial _ s valid

#print axioms standard_schedule
#print axioms observed
#print axioms same
#print axioms object
end Sator.Native
