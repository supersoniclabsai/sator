import TensorPortable

/-! The concrete certificate supplies only data. Its kernel-checked
    obligations are safety, the exact binary, and the conditional agreement
    of the three execution models for every input byte string. -/
namespace Sator.TensorReview
open TensorMemory TensorPortable TensorProgram

def AllInputs {w : Nat} (p : Plan) (norm : BitVec (8*w) → BitVec (8*w))
    (cpu gpu web : Stage (BitVec (8*w))) : Prop :=
  ∀ (data : List Byte) (hostMem deviceMem webMem : Nat → BitVec (8*w)),
    let a := cpuRequest p norm cpu hostMem data
    let b := deviceRequest p norm gpu deviceMem data
    let c := webRequest p norm web webMem data
    if data.length = width p.wide * cells p.inputs then
      ∃ answer : List Byte, a = some (answer.map Fin.val) ∧ b = some answer ∧
        c = some answer ∧ answer.length = w * p.output.dims.area
    else a = none ∧ b = none ∧ c = none

theorem all_inputs {w : Nat} {p : Plan} {norm : BitVec (8*w) → BitVec (8*w)}
    {cpu gpu web : Stage (BitVec (8*w))} (format : width p.wide = w)
    (ok : Agreement p norm cpu gpu web) : AllInputs p norm cpu gpu web := by
  intro data hostMem deviceMem webMem
  dsimp only
  split
  · exact raw_agreement ok format (by assumption) hostMem deviceMem webMem
  · exact raw_failure format norm cpu gpu web (by assumption) hostMem deviceMem webMem

structure Reviewed (p : Plan) (name : String) (data : List Nat) : Prop where
  memory : Certified p
  exactFile : TensorWasm.image name p = data
  f32 : p.wide = false → ∀ {spec cpu gpu web : TensorBytes.Engine},
    TensorBytes.Strict spec cpu → TensorBytes.Strict spec gpu → TensorBytes.Strict spec web →
    AllInputs (w := 4) p TensorBytes.normalize (stage32 .cpu cpu)
      (stage32 .cuda gpu) (stage32 .wasm web)
  f64 : p.wide = true → ∀ {spec cpu gpu web : Tensor64.Engine},
    Tensor64.Strict spec cpu → Tensor64.Strict spec gpu → Tensor64.Strict spec web →
    AllInputs (w := 8) p Tensor64.publish (stage64 .cpu cpu)
      (stage64 .cuda gpu) (stage64 .wasm web)

theorem reviewed {p : Plan} {name : String} {data : List Nat}
    (safe : check p) (exactFile : TensorWasm.image name p = data) : Reviewed p name data := by
  have cert := sound safe
  exact ⟨cert, exactFile,
    fun h _ _ _ _ a b c =>
      all_inputs (by simp [width, h]) (portable32 a b c cert h),
    fun h _ _ _ _ a b c =>
      all_inputs (by simp [width, h]) (portable64 a b c cert h)⟩

/-- Input snapshots are lowercase hex literals. They can contain Unicode,
    quotes, control characters and arbitrary comments without introducing
    identifiers, commands, tactics or raw strings in the certificate. -/
def nibble (c : UInt8) : Option UInt8 :=
  if 48 ≤ c && c ≤ 57 then some (c - 48)
  else if 97 ≤ c && c ≤ 102 then some (c - 87)
  else none

def text (hex : String) : Option String := do
  let raw := hex.toUTF8
  if raw.size % 2 != 0 then none else
    let mut out := ByteArray.emptyWithCapacity (raw.size / 2)
    for i in [:raw.size/2] do
      let a ← nibble raw[2*i]!
      let b ← nibble raw[2*i+1]!
      out := out.push (a * 16 + b)
    String.fromUTF8? out

def binding (hex : List String) (entry : String) (p : Plan) : Bool :=
  match hex.mapM text with
  | none => false
  | some sources => TensorSource.replay sources entry p

/-- The source reader runs as a separate check. If its output agrees with
    the concrete plan, the file also passes the independent direct gate. -/
theorem binding_sound {hex : List String} {entry : String} {p : Plan} {data : List Nat}
    (ok : binding hex entry p) (cert : Reviewed p entry data) :
    ∃ sources, hex.mapM text = some sources ∧ TensorSource.read sources entry = .ok p ∧
      TensorWasm.accept sources entry data := by
  unfold binding at ok
  split at ok
  · contradiction
  · rename_i sources decoded
    have h := (TensorSource.replay_sound ok).1
    refine ⟨sources, decoded, h, ?_⟩
    simp only [TensorSource.replay, h] at ok
    simp [TensorWasm.accept, h, ← cert.exactFile, (Bool.and_eq_true_iff.mp ok).2]

end Sator.TensorReview

#print axioms Sator.TensorReview.all_inputs
#print axioms Sator.TensorReview.reviewed
#print axioms Sator.TensorReview.binding_sound
