import OperaPortable
import OperaUnifiedTargets

namespace Sator.OperaPipeline.Portable
open WasmBytes KernelSource.Web.Machine.Compilation

open FloatSource in
theorem binary64_artifacts {compiler src entry out : String}
    {seed library wasm elf ptx rom : Data} {contracts inputs : List String} {a b c : Candidate}
    (trace : Trace.inspect compiler seed src ("binary64:" ++ entry) wasm
      [("lower64",KernelSource.Web.Machine.request src entry,wasm)] = .ok ())
    (host : fpDevice .elf compiler seed src entry wasm elf = .ok ())
    (device : fpDevice .ptx compiler seed src entry wasm ptx = .ok ())
    (board : fpDevice .rtl compiler seed src entry wasm rom = .ok ())
    (cpu : Native.Direct ⟨[src],contracts,entry,inputs⟩ a out wasm elf)
    (gpu : Gpu.Direct ⟨[src],contracts,entry,inputs⟩ b out wasm ptx)
    (rtl : Circuit.Direct library ⟨[src],contracts,entry,inputs⟩ c out wasm (rom ++ library)) :
    a = b ∧ b = c ∧ Unified64 compiler seed src entry wasm ∧
    Emission compiler seed src ("elf64:" ++ entry) elf (fpPlanFor .elf src entry wasm elf) ∧
    Emission compiler seed src ("ptx64:" ++ entry) ptx (fpPlanFor .ptx src entry wasm ptx) ∧
    Emission compiler seed src ("rtl64:" ++ entry) rom (fpPlanFor .rtl src entry wasm rom) ∧
    applyMethod a.program.defs a.entry a.args = .ok a.value ∧
    Machine.runModule wasm entry a.args = some (Machine.expected a) ∧
    Machine.reported a.entry.decl.ret out = some (Machine.expected a) ∧
    (∀ l ∈ a.program.laws, l.decl.args.map Prod.snd = a.entry.decl.args.map Prod.snd ∧
      applyMethod a.program.defs l a.args = .ok 1) ∧
    (∃ p, Gpu.schedule entry wasm = some p ∧ Gpu.file entry p = some ptx ∧
      Gpu.run p a.args = some (Gpu.raw (Machine.expected a))) ∧
    ∃ p, Circuit.build entry wasm = some p ∧ Native.file p = some elf ∧
      Circuit.wrapper entry p = rom ∧ Circuit.run p a.args = some (Gpu.raw (Machine.expected a)) ∧
      X64.run elf a.args = some (Gpu.raw (Machine.expected a)) := by
  obtain ⟨app,x,seen,hx⟩ := fp_device trace host
  obtain ⟨_,y,_,gx⟩ := fp_device trace device
  obtain ⟨_,z,_,rx⟩ := fp_device trace board
  obtain ⟨ab,bc,_,_,value,vm,report,_,_,laws,registers,p,plan,image,wrapper,hw,x64⟩ :=
    standalone_targets cpu gpu rtl
  exact ⟨ab,bc,⟨app,seen⟩,⟨x,hx⟩,⟨y,gx⟩,⟨z,rx⟩,value,vm,report,laws,registers,
    p,plan,image,List.append_cancel_right wrapper,hw,x64⟩

#print axioms binary64_artifacts
end Sator.OperaPipeline.Portable
