import OperaTrace
import FloatAgreement

/-! A binary64 application is lowered by the unified Wasm compiler.
    Its kernel path must also reproduce the selected writer, and the
    writer consumes that exact Wasm intermediate. -/
namespace Sator.OperaPipeline
open WasmBytes KernelSource.Web.Machine

def Unified64 (compiler : String) (seed : Data) (src entry : String) (wasm : Data) : Prop :=
  Compilation.Generates compiler seed src ("binary64:" ++ entry) wasm ∧
  Trace.Observed compiler seed src ("binary64:" ++ entry) wasm
    [("lower64",request src entry,wasm)]

def Emitted64 (compiler : String) (seed : Data) (reader writer method src entry : String)
    (contracts : List String) (wasm file : List UInt8) : Prop :=
  Trace.inspect compiler seed src ("binary64:" ++ entry) (wasm.map UInt8.toNat)
    [("lower64",request src entry,wasm.map UInt8.toNat)] = .ok () ∧
  rebuild compiler seed writer method = .ok () ∧
  emit64 method reader writer src entry contracts = .ok (wasm,file)

theorem emitted64_sound {compiler reader writer method src entry : String} {seed : Data}
    {contracts : List String} {wasm file : List UInt8}
    (built : Emitted64 compiler seed reader writer method src entry contracts wasm file) :
    Unified64 compiler seed src entry (wasm.map UInt8.toNat) ∧
    Ran reader "lower64" (request src entry) (wasm.map UInt8.toNat) ∧
    Reproduced compiler seed writer method (wasm.map UInt8.toNat) (file.map UInt8.toNat) := by
  obtain ⟨trace,back,emit⟩ := built
  obtain ⟨lowered,written⟩ := emit64_sound emit
  refine ⟨Trace.sound trace,lowered,?_⟩
  unfold Trace.inspect at trace
  split at trace
  · contradiction
  rename_i n fixed
  exact reproduced fixed back written

open FloatSource in
theorem unified_targets {compiler reader linux cuda fpga src entry out : String}
    {seed library : Data} {contracts inputs : List String}
    {wasm elf ptx rom : List UInt8} {a b c : Candidate}
    (host : Emitted64 compiler seed reader linux "executable" src entry contracts wasm elf)
    (device : Emitted64 compiler seed reader cuda "compile" src entry contracts wasm ptx)
    (board : Emitted64 compiler seed reader fpga "compile" src entry contracts wasm rom)
    (cpu : Native.Direct ⟨[src],contracts,entry,inputs⟩ a out
      (wasm.map UInt8.toNat) (elf.map UInt8.toNat))
    (gpu : Gpu.Direct ⟨[src],contracts,entry,inputs⟩ b out
      (wasm.map UInt8.toNat) (ptx.map UInt8.toNat))
    (rtl : Circuit.Direct library ⟨[src],contracts,entry,inputs⟩ c out
      (wasm.map UInt8.toNat) (rom.map UInt8.toNat ++ library)) :
    a = b ∧ b = c ∧ Unified64 compiler seed src entry (wasm.map UInt8.toNat) ∧
    Reproduced compiler seed linux "executable" (wasm.map UInt8.toNat) (elf.map UInt8.toNat) ∧
    Reproduced compiler seed cuda "compile" (wasm.map UInt8.toNat) (ptx.map UInt8.toNat) ∧
    Reproduced compiler seed fpga "compile" (wasm.map UInt8.toNat) (rom.map UInt8.toNat) ∧
    applyMethod a.program.defs a.entry a.args = .ok a.value ∧
    Machine.runModule (wasm.map UInt8.toNat) entry a.args = some (Machine.expected a) ∧
    Machine.reported a.entry.decl.ret out = some (Machine.expected a) ∧
    (∀ l ∈ a.program.laws, l.decl.args.map Prod.snd = a.entry.decl.args.map Prod.snd ∧
      applyMethod a.program.defs l a.args = .ok 1) ∧
    (∃ p, Gpu.schedule entry (wasm.map UInt8.toNat) = some p ∧
      Gpu.file entry p = some (ptx.map UInt8.toNat) ∧
      Gpu.run p a.args = some (Gpu.raw (Machine.expected a))) ∧
    ∃ p, Circuit.build entry (wasm.map UInt8.toNat) = some p ∧
      Native.file p = some (elf.map UInt8.toNat) ∧ Circuit.wrapper entry p = rom.map UInt8.toNat ∧
      Circuit.run p a.args = some (Gpu.raw (Machine.expected a)) ∧
      X64.run (elf.map UInt8.toNat) a.args = some (Gpu.raw (Machine.expected a)) := by
  obtain ⟨same,_,hx⟩ := emitted64_sound host
  obtain ⟨_,_,gx⟩ := emitted64_sound device
  obtain ⟨_,_,rx⟩ := emitted64_sound board
  obtain ⟨ab,bc,_,_,value,vm,report,_,_,laws,registers,p,plan,image,wrapper,hw,x64⟩ :=
    standalone_targets cpu gpu rtl
  exact ⟨ab,bc,same,hx,gx,rx,value,vm,report,laws,registers,
    p,plan,image,List.append_cancel_right wrapper,hw,x64⟩

#print axioms emitted64_sound
#print axioms unified_targets
end Sator.OperaPipeline
