import OperaPortable
import OperaScalarTargets

namespace Sator.OperaPipeline.Portable
open WasmBytes KernelSource.Web.Machine.Compilation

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

#print axioms scalar_artifacts
end Sator.OperaPipeline.Portable
