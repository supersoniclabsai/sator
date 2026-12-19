import Laws
import Containers
import CAbiBytes

/-! Translation validation of a concrete scalar method. Validate the
    unoptimized and emitted programs with the independent checker.
    The output is the result of the original program, even if the user
    supplied a much weaker law. -/
namespace Sator.Certificate
open Core Target Laws Interop CAbi

def typed (types : List Ty) (out : Ty) (b : Body) : Bool :=
  b.arity == types.length && match check noImports b.code b.arity (context types) with
    | none => false
    | some Δ => Δ b.output == some out

theorem evidence {types : List Ty} {out : Ty} {b : Body}
    (valid : typed types out b) :
    b.arity = types.length ∧ ∃ Δ,
    check noImports b.code types.length (context types) = some Δ ∧ Δ b.output = some out := by
  simp only [typed, Bool.and_eq_true, beq_iff_eq] at valid
  refine ⟨valid.1, ?_⟩
  have h := valid.2
  rw [valid.1] at h
  cases eq : check noImports b.code types.length (context types) with
  | none => simp [eq] at h
  | some Δ => exact ⟨Δ, rfl, by simpa [eq] using h⟩

def fitsB : X → Bool
  | .imm _ => true
  | .load i | .store i | .alu _ i | .cmpOne i | .ifNe i => decide (4*i < 2^31)

theorem fits {xs : List X} (ok : xs.all fitsB) : ∀ x ∈ xs, X86.fits x := by
  intro x hx
  have h := List.all_eq_true.mp ok x hx
  cases x <;> simp_all only [fitsB, X86.fits, decide_eq_true_eq]

def instructions (b : Body) := Leaf.emitBody b.code b.arity b.output none

def machineBytes (b : Body) : List Nat := (instructions b).flatMap X86.encode

def wrapped (abi : Leaf.Abi) (types : List Ty) (b : Body) :=
  Containers.text abi types (types.length + b.code.length) (machineBytes b)

def ready (b : Body) : Bool :=
  (emitX b.code b.arity).all fitsB && (instructions b).all fitsB

/-- The proof checks the frame displacements, arities, return types and every
    referenced operand. It also checks preservation for every valid input. -/
structure Valid (types : List Ty) (out : Ty) (source target : Body) : Prop where
  original : typed types out source
  transformed : typed types out target
  frame : ready target
  preserved : Refines (Models (context types)) source target

def observe (n : Nat) (actual suffix : List Nat) (s : CPU) :=
  (X86.runBytes n (actual ++ suffix) s).map (fun p => (Bytes.encode p.1.eax,p.2))

def Agreement (types : List Ty) (out : Ty) (source target : Body)
    (native : List Nat → CPU → Option (Bytes.Data × List Nat)) :=
  ∀ (s : CPU) (count lane : Nat) (data old : Nat → W) (suffix : List Nat)
      (σ : Type) (host : Host σ) (calls : Local σ) (w : World σ),
    Models (context types) s.mem → lane < count →
    (∀ i < types.length, data (i * count + lane) = s.mem i) →
    let answer := Bytes.encode (result source s.mem)
    CAbiBytes.output host calls w types target.code target.output out s.mem = some answer ∧
    Bytes.reduced target.code types.length target.output s.mem = some answer ∧
    Bytes.stack target.code types.length target.output s.mem = some answer ∧
    Bytes.hardware target.code types.length target.output s.mem = answer ∧
    Bytes.gpu target.code types.length target.output count lane data old = answer ∧
    native suffix s = some (answer,suffix)

def Same (types : List Ty) (out : Ty) (source target : Body) (actual : List Nat) :=
  Agreement types out source target (observe (instructions target).length actual)

theorem with_native {types : List Ty} {out : Ty} {source target : Body}
    {f g : List Nat → CPU → Option (Bytes.Data × List Nat)}
    (h : Agreement types out source target f)
    (native : ∀ tail s, Models (context types) s.mem →
        g tail s = some (Bytes.encode (result source s.mem),tail)) :
    Agreement types out source target g := by
  intro s count lane data old tail σ host calls w model active input
  obtain ⟨c,net,stack,hardware,gpu,_⟩ :=
    h s count lane data old tail σ host calls w model active input
  exact ⟨c,net,stack,hardware,gpu,native tail s model⟩

theorem correct {types : List Ty} {out : Ty} {source target : Body} {actual : List Nat}
    (h : Valid types out source target) (bytes : machineBytes target = actual) :
    Same types out source target actual := by
  subst actual
  obtain ⟨n,Δ,ok,ret⟩ := evidence h.transformed
  have frame := h.frame
  simp only [ready, instructions, Bool.and_eq_true, n] at frame
  intro s count lane data old suffix σ host calls w model active input
  obtain ⟨c,net,stack,hardware,_,gpu⟩ :=
    CAbiBytes.active_lane types target.code target.output s count lane data old host calls w
      model ok ret (fits frame.1) active input
  dsimp only
  rw [h.preserved _ model]
  simp only [result, machineBytes, instructions, n]
  exact ⟨c,net,stack,hardware,gpu,Leaf.bytes_result _ _ _ _ _ (Bytes.local_code ok) (fits frame.2)⟩

/-- An object is checked against its actual text bytes, including argument
    loads and stack restoration. The decoder starts at the end of the
    prologue with the ABI parameters already installed. -/
theorem object {types : List Ty} {out : Ty} {source target : Body}
    {abi : Leaf.Abi} {actual : List Nat}
    (h : Valid types out source target) (bytes : wrapped abi types target = actual)
    (s : CPU) (valid : Models (context types) s.mem) (suffix : List Nat) :
    let slots := types.length + target.code.length
    (X86.runBytes (instructions target).length
      ((actual ++ suffix).drop (Containers.start abi types slots).length) s).map
      (fun p => (Bytes.encode p.1.eax,p.2)) =
    some (Bytes.encode (result source s.mem), Containers.finish abi slots ++ suffix) := by
  subst actual
  obtain ⟨n,Δ,ok,ret⟩ := evidence h.transformed
  have frame := h.frame
  rw [h.preserved _ valid]
  simp only [ready, instructions, Bool.and_eq_true, n] at frame
  simp only [wrapped, machineBytes, instructions, result, n]
  exact Containers.decoded abi types target.code target.output s suffix
    (Bytes.local_code ok) (fits frame.2)

#print axioms evidence
#print axioms fits
#print axioms correct
#print axioms object
end Sator.Certificate
