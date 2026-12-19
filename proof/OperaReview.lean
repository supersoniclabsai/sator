import OperaAllInputs

/-! Check a single immutable set of portable outputs. The Verilog file
    contains the emitted wrapper followed by the reviewed RTL library. -/
namespace Sator.OperaPipeline.Portable
open FloatSource WasmBytes KernelSource.Web.Machine.Compilation

def review (compiler : String) (seed : Data) (src entry : String)
    (wasm elf ptx verilog library : Data) : Bool :=
  let rom := verilog.take (verilog.length - library.length)
  rom ++ library == verilog &&
  X64.Primitive.check [src] entry wasm elf &&
  Gpu.Primitive.check [src] entry wasm ptx &&
  Circuit.Primitive.check library [src] entry wasm verilog &&
  traceOK (Trace.inspect compiler seed src ("binary64:" ++ entry) wasm
    [("lower64",KernelSource.Web.Machine.request src entry,wasm)]) &&
  traceOK (fpDevice .elf compiler seed src entry wasm elf) &&
  traceOK (fpDevice .ptx compiler seed src entry wasm ptx) &&
  traceOK (fpDevice .rtl compiler seed src entry wasm rom)

theorem review_sound {compiler src entry : String} {seed wasm elf ptx verilog library : Data}
    (ok : review compiler seed src entry wasm elf ptx verilog library) :
    ∃ rom, rom ++ library = verilog ∧
      Generates compiler seed src ("binary64:" ++ entry) wasm ∧
      Trace.Observed compiler seed src ("binary64:" ++ entry) wasm
        [("lower64",KernelSource.Web.Machine.request src entry,wasm)] ∧
      Written .elf compiler seed src entry wasm elf ∧
      Written .ptx compiler seed src entry wasm ptx ∧
      Written .rtl compiler seed src entry wasm rom ∧
      Agreement src entry wasm elf ptx rom library := by
  simp only [review,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨file,cpu⟩,gpu⟩,rtl⟩,web⟩,host⟩,device⟩,board⟩ := ok
  refine ⟨_,file,all_inputs (traceOK_ok web) (traceOK_ok host) (traceOK_ok device)
    (traceOK_ok board) cpu gpu ?_⟩
  rw [file]
  exact rtl

#print axioms review_sound
end Sator.OperaPipeline.Portable
