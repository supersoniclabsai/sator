import Verdict

/-! Bind a concrete runtime observation to the independently read scalar
    entry. All values use the existing 32-bit ABI, including narrow widths. -/
namespace Sator.Observation
open Core Laws Verdict Interop

def valid : List Ty → List W → Bool
  | [], [] => true
  | .word :: ts, _ :: xs => valid ts xs
  | .bit :: ts, x :: xs => (x == 0 || x == 1) && valid ts xs
  | _, _ => false

theorem arguments {ts : List Ty} {xs : List W} (ok : valid ts xs) : ArgTypes ts xs := by
  induction ts generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .nil
    | cons _ _ => contradiction
  | cons t ts ih =>
    cases xs with
    | nil => cases t <;> contradiction
    | cons x xs =>
      cases t with
      | word => exact .cons True.intro (ih ok)
      | bit =>
        simp [valid] at ok
        exact .cons ok.1 (ih ok.2)

def matchesResult (c : Candidate) (args : List W) (value : W) : Bool :=
  valid c.root.types args && result c.root.body (params args) == value

theorem observation_sound {i : Input} {d : Data} {c : Candidate} {args : List W} {value : W}
    (ok : Accepted i d c) (seen : matchesResult c args value) :
    ArgTypes c.root.types args ∧ Well c.root.out value ∧
    result c.root.body (params args) = value ∧ result c.target (params args) = value := by
  simp only [matchesResult, Bool.and_eq_true, beq_iff_eq] at seen
  have typed := arguments seen.1
  have models := CAbi.arg_slots typed
  have gateOk := ok.2.1
  simp only [gate, Bool.and_eq_true] at gateOk
  have root : wellTyped c.root := by grind
  refine ⟨typed, ?_, seen.2, (ok.2.2.1 _ models).symm.trans seen.2⟩
  rw [← seen.2]
  exact types_sound root _ models

/-- A concrete accepted word fixes the four little-endian result bytes
    across the modeled backends. Native registers, PTX scratch and the
    remaining lanes can start with arbitrary values. -/
theorem backend_bytes {i : Input} {d : Data} {c : Candidate} {args : List W} {value : W}
    (ok : Accepted i d c) (seen : matchesResult c args value)
    (s : Target.CPU) (input : s.mem = params args)
    (initial : RegisterBytes.Initial) (tail : List Nat)
    (count lane : Nat) (data old scratch : Env) (pred : Bool)
    (active : lane < count) (column : ∀ j < c.root.types.length, data (j*count+lane) = s.mem j)
    (host : Host σ) (calls : Local σ) (w : World σ) :
    let b := c.target
    let ts := c.root.types
    let f := artifacts c d.x86
    let answer := Bytes.encode value
    d.outputs = outputs f ∧
    Native.observe f.plan b f.x86 initial tail s = some (answer,tail) ∧
    Bytes.reduced b.code ts.length b.output s.mem = some answer ∧
    (WasmBytes.runModule (bytes c.root.name) ts b.code.length
      (WasmBytes.instructions b.code ts.length b.output).length s.mem f.wasm).map Bytes.encode =
      some answer ∧
    CAbiBytes.output host calls w ts b.code b.output c.root.out s.mem = some answer ∧
    (TextBytes.rtl ts b.code b.output c.root.out s.mem).map Bytes.encode = some answer ∧
    (TextBytes.runLane ts b.code b.output count lane data old scratch pred).map Bytes.encode =
      some answer := by
  obtain ⟨typed,_,same,_⟩ := observation_sound ok seen
  have model := CAbi.arg_slots typed
  rw [← input] at model same
  obtain ⟨_,_,_,_,_,_,_,_,_,files,checked⟩ := accepted_sound ok
  obtain ⟨_,_,all,_,_,_,_,_,_,_,_,_,texts,modules⟩ := checked
  obtain ⟨cOutput,net,_,_,_,native⟩ :=
    all initial s count lane data old tail σ host calls w model active column
  obtain ⟨wasm,rtl⟩ := modules s.mem model
  obtain ⟨rtlText,ptx,_⟩ :=
    texts s.mem count lane data old scratch pred σ host calls w model active column
  rw [Option.some.inj (rtlText.symm.trans rtl)] at ptx
  rw [← same]
  exact ⟨files,native,net,wasm,cOutput,rtl,ptx⟩

end Sator.Observation

#print axioms Sator.Observation.observation_sound
#print axioms Sator.Observation.backend_bytes
