import OperaPipeline
import KernelCompiler

/-! Bind OPERA's source-level stage executions to Wasm images produced
    by the same self-reproducing compiler. Check the compiler fixed point
    once per build. The intermediate between scalar stages is U32 MIR,
    so the stage invocation must preserve words, not just bytes. -/
namespace Sator.OperaPipeline
open KernelSource KernelSource.Web KernelSource.Web.Machine WasmBytes

def rebuild (compiler : String) (seed : Data) (src name : String) : R Unit :=
  match Compilation.produce compiler seed src name with
  | none => .error "compiler could not build OPERA stage"
  | some wasm =>
    match KernelSource.read src with
    | .error e => .error e
    | .ok book =>
      match book.findIdx? (·.name == name) with
      | none => .error "missing OPERA stage"
      | some id =>
        match translate book book with
        | .error e => .error e
        | .ok methods =>
          if image methods name id == wasm then
            if decodeImage methods wasm = some methods then .ok ()
            else .error "OPERA stage decoding failed"
          else .error "rebuilt OPERA stage differs from source"

def Reproduced (compiler : String) (seed : Data) (src name : String) (input out : Data) : Prop :=
  ∃ wasm book methods id,
    Compilation.Generates compiler seed src name wasm ∧
    KernelSource.read src = .ok book ∧ book.findIdx? (·.name == name) = some id ∧
    Linked book book methods ∧ image methods name id = wasm ∧
    decodeImage methods wasm = some methods ∧ invokeWords methods id input budget = some out

theorem reproduced {compiler src name : String} {seed input out : Data} {count : Nat}
    (fixed : replay compiler seed = .ok count)
    (built : rebuild compiler seed src name = .ok ())
    (ran : Ran src name input out) : Reproduced compiler seed src name input out := by
  obtain ⟨book,ms,id,source,found,linked,executed⟩ := ran
  have translated : translate book book = .ok ms := by
    suffices ∀ ds methods, Linked book ds methods → translate book ds = .ok methods from
      this _ _ linked
    intro ds methods h
    induction h with
    | nil => rfl
    | cons head _ ih => simp [translate,head,ih]
  unfold rebuild at built
  split at built
  · contradiction
  rename_i wasm produced
  simp only [source,found,translated] at built
  split at built
  case isFalse => contradiction
  rename_i same
  split at built
  case isFalse => contradiction
  rename_i decoded
  refine ⟨wasm,book,ms,id,Compilation.sound ?_,source,found,linked,
          beq_iff_eq.mp same,decoded,executed⟩
  simp [Compilation.certify,fixed,produced]

theorem rebuilt_scalar {compiler reader writer src entry : String} {seed : Data}
    {contracts : List String} {count : Nat} {bytes : List UInt8}
    (fixed : replay compiler seed = .ok count)
    (front : rebuild compiler seed reader "lower_linked" = .ok ())
    (back : rebuild compiler seed writer "compile" = .ok ())
    (ok : build reader (some writer) src entry contracts = .ok bytes) :
    ∃ book root mir, VerifySource.read [src] contracts = .ok book ∧
      book.defs.find? (·.name == entry) = some root ∧
      Reproduced compiler seed reader "lower_linked" (request src entry) mir ∧
      wire root = some mir ∧ Reproduced compiler seed writer "compile" mir (bytes.map UInt8.toNat) := by
  have link : linked reader writer src entry contracts = .ok (bytes.map UInt8.toNat) := build_sound ok
  obtain ⟨book,root,mir,source,found,lowered,eq,written⟩ := linked_sound link
  exact ⟨book,root,mir,source,found,reproduced fixed front lowered,eq,reproduced fixed back written⟩

theorem rebuilt_binary64 {compiler reader src entry : String} {seed : Data}
    {contracts : List String} {count : Nat} {wasm : List UInt8}
    (fixed : replay compiler seed = .ok count)
    (front : rebuild compiler seed reader "lower64" = .ok ())
    (ok : build reader none src entry contracts = .ok wasm) :
    Reproduced compiler seed reader "lower64" (request src entry) (wasm.map UInt8.toNat) :=
  reproduced fixed front (build_sound ok)

theorem rebuilt_device64 {compiler reader writer method src entry : String} {seed : Data}
    {contracts : List String} {count : Nat} {wasm file : List UInt8}
    (fixed : replay compiler seed = .ok count)
    (front : rebuild compiler seed reader "lower64" = .ok ())
    (back : rebuild compiler seed writer method = .ok ())
    (ok : emit64 method reader writer src entry contracts = .ok (wasm,file)) :
    Reproduced compiler seed reader "lower64" (request src entry) (wasm.map UInt8.toNat) ∧
    Reproduced compiler seed writer method (wasm.map UInt8.toNat) (file.map UInt8.toNat) := by
  obtain ⟨lowered,written⟩ := emit64_sound ok
  exact ⟨reproduced fixed front lowered,reproduced fixed back written⟩

#print axioms rebuilt_scalar
#print axioms rebuilt_binary64
#print axioms rebuilt_device64
end Sator.OperaPipeline
