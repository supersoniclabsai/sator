import OperaPortableFloat

/-! Check a concrete binary64 call, including all its contracts. The
    supplied result is checked against the original source and all four
    outputs must come from the same self-reproducing OPERA compiler. -/
namespace Sator.OperaPipeline.Portable
open WasmBytes FloatSource

def callGates (compiler : String) (seed : Data) (src entry out : String)
    (wasm elf ptx verilog library : Data) (c : Candidate) : Bool :=
  let rom := verilog.take (verilog.length - library.length)
  rom ++ library == verilog && c.entry.decl.name == entry &&
    c.program.laws.all (holds c.program c.entry c.args) && matchesValue c out &&
    Web.checkBytes c wasm && Machine.agrees c wasm &&
    Native.check c wasm elf && Gpu.check c wasm ptx && Circuit.check library c wasm verilog &&
    traceOK (Trace.inspect compiler seed src ("binary64:" ++ entry) wasm
      [("lower64",KernelSource.Web.Machine.request src entry,wasm)]) &&
    traceOK (fpDevice .elf compiler seed src entry wasm elf) &&
    traceOK (fpDevice .ptx compiler seed src entry wasm ptx) &&
    traceOK (fpDevice .rtl compiler seed src entry wasm rom)

def reviewCall (compiler : String) (seed : Data) (src entry out : String)
    (contracts inputs : List String) (wasm elf ptx verilog library : Data) : Option Candidate :=
  match derive ⟨[src],contracts,entry,inputs⟩ with
  | .error _ => none
  | .ok c =>
    if callGates compiler seed src entry out wasm elf ptx verilog library c then some c else none

private theorem call_origin {compiler src entry out : String}
    {seed wasm elf ptx verilog library : Data} {contracts inputs : List String} {c : Candidate}
    (ok : reviewCall compiler seed src entry out contracts inputs wasm elf ptx verilog library = some c) :
    derive ⟨[src],contracts,entry,inputs⟩ = .ok c ∧
    callGates compiler seed src entry out wasm elf ptx verilog library c := by
  unfold reviewCall at ok
  split at ok
  · contradiction
  rename_i a source
  split at ok
  case isFalse => contradiction
  rename_i gates
  cases ok
  exact ⟨source,gates⟩

theorem reviewCall_sound {compiler src entry out : String}
    {seed wasm elf ptx verilog library : Data} {contracts inputs : List String} {c : Candidate}
    (ok : reviewCall compiler seed src entry out contracts inputs wasm elf ptx verilog library = some c) :
    read [src] contracts = .ok c.program ∧ c.program.defs[c.id]? = some c.entry ∧
    c.entry.decl.name = entry ∧ arguments c.entry inputs = some c.args ∧
    ∃ rom, rom ++ library = verilog ∧ Unified64 compiler seed src entry wasm ∧
    Emission compiler seed src ("elf64:" ++ entry) elf (fpPlanFor .elf src entry wasm elf) ∧
    Emission compiler seed src ("ptx64:" ++ entry) ptx (fpPlanFor .ptx src entry wasm ptx) ∧
    Emission compiler seed src ("rtl64:" ++ entry) rom (fpPlanFor .rtl src entry wasm rom) ∧
    applyMethod c.program.defs c.entry c.args = .ok c.value ∧
    Machine.runModule wasm entry c.args = some (Machine.expected c) ∧
    Machine.reported c.entry.decl.ret out = some (Machine.expected c) ∧
    (∀ l ∈ c.program.laws, l.decl.args.map Prod.snd = c.entry.decl.args.map Prod.snd ∧
      applyMethod c.program.defs l c.args = .ok 1) ∧
    (∃ p, Gpu.schedule entry wasm = some p ∧ Gpu.file entry p = some ptx ∧
      Gpu.run p c.args = some (Gpu.raw (Machine.expected c))) ∧
    ∃ p, Circuit.build entry wasm = some p ∧ Native.file p = some elf ∧
      Circuit.wrapper entry p = rom ∧ Circuit.run p c.args = some (Gpu.raw (Machine.expected c)) ∧
      X64.run elf c.args = some (Gpu.raw (Machine.expected c)) := by
  obtain ⟨origin,gates⟩ := call_origin ok
  simp only [callGates,Bool.and_eq_true,beq_iff_eq] at gates
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨file,name⟩,laws⟩,value⟩,bytes⟩,run⟩,cpu⟩,gpu⟩,rtl⟩,web⟩,host⟩,device⟩,board⟩ := gates
  have direct : Web.Direct ⟨[src],contracts,entry,inputs⟩ c out wasm :=
    ⟨origin,name,laws,value,bytes⟩
  obtain ⟨source,selected,_,args,_⟩ := invocation_sound origin name laws value
  have linux : Native.Direct ⟨[src],contracts,entry,inputs⟩ c out wasm elf := ⟨direct,run,cpu⟩
  have lanes : Gpu.Direct ⟨[src],contracts,entry,inputs⟩ c out wasm ptx := ⟨direct,run,gpu⟩
  have circuit : Circuit.Direct library ⟨[src],contracts,entry,inputs⟩ c out wasm
      (verilog.take (verilog.length - library.length) ++ library) := by
    rw [file]
    exact ⟨direct,run,rtl⟩
  exact ⟨source,selected,name,args,_,file,(binary64_artifacts (traceOK_ok web)
    (traceOK_ok host) (traceOK_ok device) (traceOK_ok board) linux lanes circuit).2.2⟩

#print axioms reviewCall_sound
end Sator.OperaPipeline.Portable
