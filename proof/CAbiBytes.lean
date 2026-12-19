import CAbi
import Bytes

/-! C entry, interaction reduction and post-link targets produce identical
    scalar return bytes. Only the declared argument slots need agree. -/
namespace Sator.CAbiBytes

open Sator.Core Sator.Interop Sator.CAbi Sator.Target

def Agree (Γ : Ctx) (ρ τ : Env) : Prop := ∀ i t, Γ i = some t → ρ i = τ i

theorem step_agrees {Γ : Ctx} {ρ τ : Env} {u : Ty} {i : Inst}
    (same : Agree Γ ρ τ) (ok : infer noImports Γ i = some u) :
    run noCalls ρ i = run noCalls τ i := by
  cases i with
  | binary op a b =>
    cases ha : Γ a with
    | none => simp [infer, ha] at ok
    | some t =>
      by_cases hb : Γ b = some t
      · simp [run, same a t ha, same b t hb]
      · simp [infer, ha, hb] at ok
  | select c a b =>
    simp only [infer] at ok
    split at ok
    · rename_i guard
      simp [run, same c _ guard.1, same a _ ok, same b _ (guard.2.symm.trans ok)]
    · contradiction
  | _ => rfl

theorem result_agrees {Γ Δ : Ctx} {ρ τ : Env} {n r : Nat}
    {out : Ty} {code : List Inst} (same : Agree Γ ρ τ)
    (ok : check noImports code n Γ = some Δ) (ret : Δ r = some out) :
    execute noCalls code n ρ r = execute noCalls code n τ r := by
  induction code generalizing n Γ ρ τ with
  | nil =>
    simp [check] at ok
    subst Δ
    exact same r out ret
  | cons i rest ih =>
    cases hi : infer noImports Γ i with
    | none => simp [check, hi] at ok
    | some t =>
      rw [execute, execute, step_agrees same hi]
      apply ih (Γ := put Γ n (some t)) _ (by simpa [check, hi] using ok)
      intro j k h
      by_cases eq : j = n
      · simp [put, eq]
      · simp [put, eq, same j k (by simpa [put, eq] using h)]

def inputs (types : List Ty) (ρ : Env) : List W :=
  (List.range types.length).map ρ

theorem inputs_typed {types : List Ty} {ρ : Env} (h : Models (context types) ρ) :
    ArgTypes types (inputs types ρ) := by
  induction types generalizing ρ with
  | nil => exact .nil
  | cons t ts ih =>
    simp only [inputs, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    exact .cons (h 0 t rfl) (ih (ρ := ρ ∘ Nat.succ) (fun i k => h (i+1) k))

theorem slots_agree (types : List Ty) (ρ : Env) :
    Agree (context types) (params (inputs types ρ)) ρ := by
  intro i t good
  have lt : i < types.length := (List.getElem?_eq_some_iff.mp good).choose
  have index : i < (List.range types.length).length := by simpa using lt
  simp [params, inputs, List.getElem?_map, List.getElem?_eq_getElem index]

def output (host : Host σ) (calls : Local σ) (w : World σ)
    (types : List Ty) (code : List Inst) (r : Nat) (ret : Ty) (ρ : Env) : Option Bytes.Data :=
  (exportedCall host calls w types code r ret (inputs types ρ)).map (fun p => Bytes.encode p.1)

theorem c_result (host : Host σ) (calls : Local σ) (w : World σ)
    {types : List Ty} {code : List Inst} {r : Nat} {out : Ty} {ρ : Env} {Δ : Ctx}
    (valid : Models (context types) ρ)
    (ok : check noImports code types.length (context types) = some Δ) (ret : Δ r = some out) :
    output host calls w types code r out ρ =
    some (Bytes.encode (execute noCalls code types.length ρ r)) := by
  rw [output, abi host calls w ok ret (pack_preserves (inputs_typed valid)),
    result_agrees (slots_agree types ρ) ok ret]
  rfl

def Matched (types : List Ty) (code : List Inst) (r : Nat) (out : Ty) (s : CPU)
    (count lane : Nat) (data old : Nat → W) (host : Host σ) (calls : Local σ) (w : World σ) :=
  let answer := Bytes.encode (execute noCalls code types.length s.mem r)
  output host calls w types code r out s.mem = some answer ∧
  Bytes.reduced code types.length r s.mem = some answer ∧
  Bytes.stack code types.length r s.mem = some answer ∧
  Bytes.hardware code types.length r s.mem = answer ∧
  Bytes.native code types.length r s = some answer ∧
  Bytes.gpu code types.length r count lane data old = answer

/-- The C ABI case under the premises of Bytes.agreement. -/
theorem agreement (types : List Ty) (code : List Inst) (r : Nat) (s : CPU) (count lane : Nat)
    (data old : Nat → W) (host : Host σ) (calls : Local σ) (w : World σ)
    {out : Ty} {Δ : Ctx}
    (valid : Models (context types) s.mem)
    (ok : check noImports code types.length (context types) = some Δ) (ret : Δ r = some out)
    (frame : ∀ x ∈ emitX code types.length, X86.fits x)
    (inRange : lane < count) (input : Batch.column data count lane = s.mem) :
    Matched types code r out s count lane data old host calls w :=
  ⟨c_result host calls w valid ok ret,
    Bytes.agreement code types.length r s count lane data old valid ok ret frame inRange input⟩

/-- A real GPU buffer need store only the declared rows. Excess scratch
    addresses can map to arbitrary words on every target independently. -/
theorem active_lane (types : List Ty) (code : List Inst) (r : Nat) (s : CPU) (count lane : Nat)
    (data old : Nat → W) (host : Host σ) (calls : Local σ) (w : World σ)
    {out : Ty} {Δ : Ctx}
    (valid : Models (context types) s.mem)
    (ok : check noImports code types.length (context types) = some Δ) (ret : Δ r = some out)
    (frame : ∀ x ∈ emitX code types.length, X86.fits x)
    (inRange : lane < count) (input : ∀ i < types.length, data (i * count + lane) = s.mem i) :
    Matched types code r out s count lane data old host calls w := by
  have same : Agree (context types) (Batch.column data count lane) s.mem := by
    intro i t known
    exact input i (List.getElem?_eq_some_iff.mp known).choose
  have localCode := Bytes.local_code ok
  obtain ⟨net, compiled, done, _⟩ := Mir.checked_reduction code r types.length s.mem noCalls valid ok ret
  refine ⟨c_result host calls w valid ok ret, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Bytes.reduced, compiled, done]
  · rw [Bytes.stack, stack_correct code [] localCode closed valid ok]
    rfl
  · rw [Bytes.hardware, comb_correct code types.length s.mem noCalls localCode]
  · rw [Bytes.native, X86.decoded_result code s types.length noCalls localCode frame]
    rfl
  · rw [Bytes.gpu, Batch.active code types.length r count lane data old inRange]
    exact congrArg Bytes.encode (result_agrees same ok ret)

/-- One entry point for generated translation-validation obligations.
    No change to a C source byte is accepted by the printer equality. -/
theorem validated {label actual : String} {types : List Ty} {code : List Inst}
    {r : Nat} {out : Ty} {Δ : Ctx}
    (same : text label types code r = actual)
    (ok : check noImports code types.length (context types) = some Δ)
    (ret : Δ r = some out)
    (frame : ∀ x ∈ emitX code types.length, X86.fits x) :
    utf8 actual = bytes label types code r ∧
    ∀ (s : CPU) (count lane : Nat) (data old : Nat → W)
      (host : Host σ) (calls : Local σ) (w : World σ),
      Models (context types) s.mem → lane < count →
      (∀ i < types.length, data (i * count + lane) = s.mem i) →
      Matched types code r out s count lane data old host calls w := by
  subst actual
  exact ⟨rfl, fun s count lane data old host calls w valid inRange input =>
    active_lane types code r s count lane data old host calls w valid ok ret frame inRange input⟩

#print axioms result_agrees
#print axioms c_result
#print axioms agreement
#print axioms active_lane
#print axioms validated
end Sator.CAbiBytes
