import OperaTrace

/-! A portable seed must reproduce its own bytes, emit the application
    Wasm and also produce the target file in a separate execution of that
    same seed. Both executions are observed inside the decoded machine. -/
namespace Sator.OperaPipeline.Portable
open KernelSource KernelSource.Web.Machine WasmBytes Trace

inductive Target where
  | elf | ptx | rtl

def tag : Target → String
  | .elf => "elf"
  | .ptx => "ptx"
  | .rtl => "rtl"

def fpWriter : Target → String
  | .elf => "executable"
  | .ptx => "fp_ptx"
  | .rtl => "fp_rtl"

def scalarPlanFor (t : Target) (src entry : String) (mir file : Data) : List Stage :=
  [("lower_linked",request src entry,mir),("scalar_" ++ tag t,mir,file)]

def fpPlanFor (t : Target) (src entry : String) (wasm file : Data) : List Stage :=
  [("lower64",request src entry,wasm),(fpWriter t,wasm,file)]

/-- A fresh execution may share the fixed point only for identical
    compiler source and seed. It must still decode and check every event. -/
theorem shared {compiler src name other : String} {seed wasm file : Data} {first second : List Stage}
    (web : inspect compiler seed src name wasm first = .ok ())
    (device : observe compiler seed src other file second = .ok ()) :
    inspect compiler seed src other file second = .ok () := by
  unfold inspect at web ⊢
  split at web
  · contradiction
  exact device

def scalarDevice (t : Target) (compiler : String) (seed : Data) (src entry : String)
    (contracts : List String) (file : Data) : R Unit :=
  match VerifySource.read [src] contracts with
  | .error e => .error e
  | .ok book =>
    match book.defs.find? (·.name == entry) with
    | none => .error "missing scalar entry"
    | some root =>
      match wire root with
      | none => .error "unrepresentable scalar MIR"
      | some mir => observe compiler seed src (tag t ++ ":" ++ entry) file
          (scalarPlanFor t src entry mir file)

theorem scalar_device {t : Target} {compiler src entry : String} {contracts : List String}
    {seed wasm file : Data}
    (web : Trace.scalar compiler seed src entry contracts wasm = .ok ())
    (device : scalarDevice t compiler seed src entry contracts file = .ok ()) :
    Compilation.Generates compiler seed src ("scalar:" ++ entry) wasm ∧
    Compilation.Generates compiler seed src (tag t ++ ":" ++ entry) file ∧
    ∃ book root mir, VerifySource.read [src] contracts = .ok book ∧
      book.defs.find? (·.name == entry) = some root ∧ wire root = some mir ∧
      Observed compiler seed src ("scalar:" ++ entry) wasm (scalarPlan src entry mir wasm) ∧
      Observed compiler seed src (tag t ++ ":" ++ entry) file (scalarPlanFor t src entry mir file) := by
  obtain ⟨gen,book,root,mir,source,found,wired,seen⟩ := scalar_sound web
  simp only [Trace.scalar,source,found,wired] at web
  simp only [scalarDevice,source,found,wired] at device
  obtain ⟨emitted,events⟩ := Trace.sound (shared web device)
  exact ⟨gen,emitted,book,root,mir,source,found,wired,seen,events⟩

def fpDevice (t : Target) (compiler : String) (seed : Data) (src entry : String)
    (wasm file : Data) : R Unit :=
  observe compiler seed src (tag t ++ "64:" ++ entry) file (fpPlanFor t src entry wasm file)

theorem fp_device {t : Target} {compiler src entry : String} {seed wasm file : Data}
    (web : inspect compiler seed src ("binary64:" ++ entry) wasm
      [("lower64",request src entry,wasm)] = .ok ())
    (device : fpDevice t compiler seed src entry wasm file = .ok ()) :
    Compilation.Generates compiler seed src ("binary64:" ++ entry) wasm ∧
    Compilation.Generates compiler seed src (tag t ++ "64:" ++ entry) file ∧
    Observed compiler seed src ("binary64:" ++ entry) wasm [("lower64",request src entry,wasm)] ∧
    Observed compiler seed src (tag t ++ "64:" ++ entry) file (fpPlanFor t src entry wasm file) := by
  unfold fpDevice at device
  obtain ⟨generated,seen⟩ := Trace.sound web
  obtain ⟨emitted,events⟩ := Trace.sound (shared web device)
  exact ⟨generated,emitted,seen,events⟩

def Emission (compiler : String) (seed : Data) (src name : String)
    (file : Data) (plan : List Trace.Stage) : Prop :=
  Compilation.Generates compiler seed src name file ∧ Trace.Observed compiler seed src name file plan

def traceOK : Except String Unit → Bool
  | .ok () => true
  | .error _ => false

theorem traceOK_ok {r : Except String Unit} (h : traceOK r) : r = .ok () := by
  cases r <;> simp_all [traceOK]

#print axioms scalar_device
#print axioms fp_device
end Sator.OperaPipeline.Portable
