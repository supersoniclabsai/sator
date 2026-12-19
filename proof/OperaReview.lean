import OperaAllInputs

/-! Check a single immutable set of portable outputs. The Verilog file
    contains the emitted wrapper followed by the reviewed RTL library. -/
namespace Sator.OperaPipeline.Portable
open FloatSource WasmBytes KernelSource.Web.Machine.Compilation

private def passed : Except String Unit → Bool
  | .ok () => true
  | .error _ => false

private theorem passed_ok {r : Except String Unit} (h : passed r) : r = .ok () := by
  cases r <;> simp_all [passed]

def review (compiler : String) (seed : Data) (src entry : String)
    (wasm elf ptx verilog library : Data) : Bool :=
  let rom := verilog.take (verilog.length - library.length)
  rom ++ library == verilog &&
  X64.Primitive.check [src] entry wasm elf &&
  Gpu.Primitive.check [src] entry wasm ptx &&
  Circuit.Primitive.check library [src] entry wasm verilog &&
  passed (Trace.inspect compiler seed src ("binary64:" ++ entry) wasm
    [("lower64",KernelSource.Web.Machine.request src entry,wasm)]) &&
  passed (fpDevice .elf compiler seed src entry wasm elf) &&
  passed (fpDevice .ptx compiler seed src entry wasm ptx) &&
  passed (fpDevice .rtl compiler seed src entry wasm rom)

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
  refine ⟨_,file,all_inputs (passed_ok web) (passed_ok host) (passed_ok device)
    (passed_ok board) cpu gpu ?_⟩
  rw [file]
  exact rtl

#print axioms review_sound
end Sator.OperaPipeline.Portable
