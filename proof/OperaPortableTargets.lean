import OperaPortable
import OperaScalarTargets
import OperaUnifiedTargets

/-! Join reviews of the four artifacts from one portable compiler. Each
    device is a separate execution of the same module, with the intermediate
    observed at the actual writer call. The independent device verdicts
    establish the result, while the traces establish provenance. -/
namespace Sator.OperaPipeline.Portable
open WasmBytes KernelSource.Web.Machine.Compilation

def Emission (compiler : String) (seed : Data) (src name : String)
    (file : Data) (plan : List Trace.Stage) : Prop :=
  Generates compiler seed src name file ∧ Trace.Observed compiler seed src name file plan

theorem scalar_emission {t : Target} {compiler src entry : String} {contracts : List String}
    {seed wasm file : Data} {book : VerifySource.Book} {root : VerifySource.Method}
    (trace : Trace.scalar compiler seed src entry contracts wasm = .ok ())
    (emit : scalarDevice t compiler seed src entry contracts file = .ok ())
    (web : Verdict.Direct ⟨[src],contracts,entry⟩ book root wasm) :
    ∃ mir, wire root = some mir ∧
      Emission compiler seed src ("scalar:" ++ entry) wasm (Trace.scalarPlan src entry mir wasm) ∧
      Emission compiler seed src (tag t ++ ":" ++ entry) file (scalarPlanFor t src entry mir file) := by
  obtain ⟨app,dev,b,m,mir,source,found,wired,seen,written⟩ := scalar_device trace emit
  have eq : b = book := Except.ok.inj (source.symm.trans web.1)
  subst b
  have chosen : m = root := Option.some.inj (found.symm.trans web.2.1)
  subst m
  exact ⟨mir,wired,⟨app,seen⟩,dev,written⟩

open Core Laws OperaLinux in
theorem scalar_artifacts {compiler src entry : String} {seed wasm elf verilog ptx : Data}
    {contracts : List String} {eb wb vb pb : VerifySource.Book} {e w v p : VerifySource.Method}
    (trace : Trace.scalar compiler seed src entry contracts wasm = .ok ())
    (host : scalarDevice .elf compiler seed src entry contracts elf = .ok ())
    (board : scalarDevice .rtl compiler seed src entry contracts verilog = .ok ())
    (device : scalarDevice .ptx compiler seed src entry contracts ptx = .ok ())
    (cpu : Verdict.DirectElf ⟨[src],contracts,entry⟩ eb e elf)
    (web : Verdict.Direct ⟨[src],contracts,entry⟩ wb w wasm)
    (circuit : Verdict.DirectDevice .verilog ⟨[src],contracts,entry⟩ vb v verilog)
    (laneFile : Verdict.DirectDevice .ptx ⟨[src],contracts,entry⟩ pb p ptx)
    (initial : RegisterBytes.Initial) (s : Sator.Target.CPU)
    (typed : Models (CAbi.context e.types) s.mem)
    (count lane : Nat) (data old scratch : Nat → W) (pred : Bool) (active : lane < count)
    (input : ∀ j < e.types.length, data (j * count + lane) = s.mem j) :
    let answer := Bytes.encode (result e.body s.mem)
    let raw := Certificate.machineBytes e.body
    let native := Native.run .stack e.body raw.length initial (elf.drop (area e.types)) s
    let moduleResult := WasmBytes.runModule (Verdict.bytes w.name) w.types w.body.code.length
      (WasmBytes.instructions w.body.code w.types.length w.body.output).length s.mem wasm
    (∃ mir, wire w = some mir ∧
      Emission compiler seed src ("scalar:" ++ entry) wasm (Trace.scalarPlan src entry mir wasm) ∧
      Emission compiler seed src ("elf:" ++ entry) elf (scalarPlanFor .elf src entry mir elf) ∧
      Emission compiler seed src ("rtl:" ++ entry) verilog (scalarPlanFor .rtl src entry mir verilog) ∧
      Emission compiler seed src ("ptx:" ++ entry) ptx (scalarPlanFor .ptx src entry mir ptx)) ∧
    (∀ m ∈ wb.laws, Holds (Models (CAbi.context m.types)) m.body) ∧
    native.map Prod.fst = some answer ∧ moduleResult.map Bytes.encode = some answer ∧
    verilog = Verdict.deviceBytes .verilog e ∧ ptx = Verdict.deviceBytes .ptx e ∧
    (TextBytes.rtl e.types e.body.code e.body.output e.out s.mem).map Bytes.encode = some answer ∧
    (TextBytes.runLane e.types e.body.code e.body.output count lane data old scratch pred).map
      Bytes.encode = some answer := by
  obtain ⟨mir,wired,seen,x⟩ := scalar_emission trace host web
  obtain ⟨a,left,_,y⟩ := scalar_emission trace board web
  obtain ⟨b,right,_,z⟩ := scalar_emission trace device web
  have ha : a = mir := Option.some.inj (left.symm.trans wired)
  have hb : b = mir := Option.some.inj (right.symm.trans wired)
  subst a b
  exact ⟨⟨mir,wired,seen,x,y,z⟩,(Verdict.direct_sound web).2.2.1,
    four_targets cpu web circuit laneFile initial s typed count lane data old scratch pred active input⟩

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

#print axioms scalar_artifacts
#print axioms binary64_artifacts
end Sator.OperaPipeline.Portable
