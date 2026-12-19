import CAbi
import Link
import X86

/-! Native object boundary. Typed selection, frame ownership and successful
    calls through a compiler-generated process wrapper. -/
namespace Sator.Object
open Core Interop

inductive Format where
  | elf | coff | machX64 | machArm
  deriving DecidableEq

structure Export where
  format : Format
  name : String
  signature : Link.Sig
  deriving DecidableEq

def compatible (provided expected : Export) : Bool :=
  provided.format == expected.format && provided.name == expected.name &&
    provided.signature == expected.signature

theorem compatible_exact (a b : Export) : compatible a b ↔ a = b := by
  cases a; cases b; simp [compatible, and_assoc]

theorem distinct (f : Format) (x y : String) (s : Link.Sig) (different : x ≠ y) :
    compatible ⟨f,exported x,s⟩ ⟨f,exported y,s⟩ = false := by
  simp [compatible, export_injective, different]

def frame (slots : Nat) := 16 * ((4*slots+15) / 16)

theorem frame_ok (slots : Nat) (h : slots ≤ 1008) :
    4*slots ≤ frame slots ∧ frame slots ≤ 4032 ∧ frame slots % 16 = 0 := by
  unfold frame; omega

theorem inside {sp slots i : Nat} (low : frame slots ≤ sp) (live : i < slots) :
    sp - frame slots ≤ sp - frame slots + 4*i ∧
    sp - frame slots + 4*i + 3 < sp ∧
    sp - frame slots + frame slots = sp := by
  unfold frame at *
  omega

def accept (ts : List Ty) (args : List W) : Option (List W) := do
  let normal ← pack ts args
  if normal = args then some args else none

theorem accepted {ts : List Ty} {args : List W} :
    accept ts args = some args ↔ ArgTypes ts args := by
  constructor
  · intro h
    cases test : pack ts args with
    | none => simp [accept, test] at h
    | some result =>
      have same : result = args := by simpa [accept, test] using h
      subst result
      exact (pack_sound test).1
  · intro h
    simp [accept, pack_preserves h]

def invokeMain {σ : Type} (host : Host σ) (calls : Local σ) (w : World σ)
    (types : List Ty) (code : Block) (r : Nat) (out : Ty) (args : List W) := do
  let valid ← accept types args
  entry host calls types out code r valid w

theorem invocation {σ : Type} {host : Host σ} {calls : Local σ} {w after : World σ}
    {ts : List Ty} {code : Block} {r : Nat} {out : Ty} {args : List W}
    {v : W} {ρ : Env}
    (inputs : ArgTypes ts args) (value : Well out v)
    (returned : source host calls code (params args) w = some (v,ρ,after)) :
    invokeMain host calls w ts code r out args = some (v,after) := by
  rw [invokeMain, accepted.mpr inputs]
  exact export_sound (pack_preserves inputs) returned value

theorem closed_leaf {σ : Type} (host : Host σ) (calls : Local σ) (w : World σ)
    {ts : List Ty} {code : List Inst} {n r : Nat} {out : Ty} {args : List W}
    {Δ : Ctx} (typed : ArgTypes ts args)
    (ok : check CAbi.noImports code n (CAbi.context ts) = some Δ)
    (ret : Δ r = some out) (loc : code.all Target.localInst)
    (fits : ∀ x ∈ Target.emitX code n, X86.fits x) (a : W) (z : Bool) :
    let s : Target.CPU := ⟨params args, a, z⟩
    let callable := invokeMain host calls w ts (CAbi.block code n r) (n+code.length) out args
    callable.map Prod.fst =
      ((X86.runBytes (Target.emitX code n).length
        ((Target.emitX code n).flatMap X86.encode) s).map (fun p => p.1.mem)).map
        (fun m => m r) := by
  have sourceOk := CAbi.source_agrees host calls w code r (CAbi.arg_slots typed) ok
  have value := valid_output CAbi.closed code (CAbi.arg_slots typed) ok ret
  dsimp only
  rw [invocation typed value sourceOk, X86.decoded_result _ _ _ CAbi.noCalls loc fits]
  rfl

#print axioms compatible_exact
#print axioms frame_ok
#print axioms inside
#print axioms accepted
#print axioms invocation
#print axioms closed_leaf
end Sator.Object
