import OperaAgreement
import OperaTrace

/-! The linked scalar writers consume the same word sequence observed
    inside the unified compiler. Their outputs also pass independent
    translation and contract checks on the original request. -/
namespace Sator.OperaPipeline
open Core Laws OperaLinux

def ScalarOutput (compiler reader writer src entry : String) (seed : WasmBytes.Data)
    (contracts : List String) (file : List UInt8) : Prop :=
  rebuild compiler seed writer "compile" = .ok () ∧
  build reader (some writer) src entry contracts = .ok file

theorem scalar_output {compiler reader writer src entry : String} {seed wasm : WasmBytes.Data}
    {contracts : List String} {file : List UInt8} {book : VerifySource.Book} {root : VerifySource.Method}
    (trace : Trace.scalar compiler seed src entry contracts wasm = .ok ())
    (emit : ScalarOutput compiler reader writer src entry seed contracts file)
    (web : Verdict.Direct ⟨[src],contracts,entry⟩ book root wasm) :
    ∃ mir, wire root = some mir ∧
      Trace.Observed compiler seed src ("scalar:" ++ entry) wasm (Trace.scalarPlan src entry mir wasm) ∧
      Reproduced compiler seed writer "compile" mir (file.map UInt8.toNat) := by
  obtain ⟨_,b,m,mir,source,found,wired,seen,_,written⟩ := Trace.scalar_writer trace emit.1 emit.2
  have eq : b = book := Except.ok.inj (source.symm.trans web.1)
  subst b
  have chosen : m = root := Option.some.inj (found.symm.trans web.2.1)
  subst m
  exact ⟨mir,wired,seen,written⟩

theorem scalar_targets {compiler reader linux rtl gpu src entry : String} {seed wasm : WasmBytes.Data}
    {contracts : List String} {elf verilog ptx : List UInt8}
    {eb wb vb pb : VerifySource.Book} {e w v p : VerifySource.Method}
    (trace : Trace.scalar compiler seed src entry contracts wasm = .ok ())
    (host : ScalarOutput compiler reader linux src entry seed contracts elf)
    (board : ScalarOutput compiler reader rtl src entry seed contracts verilog)
    (device : ScalarOutput compiler reader gpu src entry seed contracts ptx)
    (cpu : Verdict.DirectElf ⟨[src],contracts,entry⟩ eb e (elf.map UInt8.toNat))
    (web : Verdict.Direct ⟨[src],contracts,entry⟩ wb w wasm)
    (circuit : Verdict.DirectDevice .verilog ⟨[src],contracts,entry⟩ vb v (verilog.map UInt8.toNat))
    (laneFile : Verdict.DirectDevice .ptx ⟨[src],contracts,entry⟩ pb p (ptx.map UInt8.toNat))
    (initial : RegisterBytes.Initial) (s : Target.CPU)
    (typed : Models (CAbi.context e.types) s.mem)
    (count lane : Nat) (data old scratch : Nat → W) (pred : Bool) (active : lane < count)
    (input : ∀ j < e.types.length, data (j * count + lane) = s.mem j) :
    let answer := Bytes.encode (result e.body s.mem)
    let raw := Certificate.machineBytes e.body
    let native := Native.run .stack e.body raw.length initial ((elf.map UInt8.toNat).drop (area e.types)) s
    let moduleResult := WasmBytes.runModule (Verdict.bytes w.name) w.types w.body.code.length
      (WasmBytes.instructions w.body.code w.types.length w.body.output).length s.mem wasm
    (∃ mir, wire w = some mir ∧
      Trace.Observed compiler seed src ("scalar:" ++ entry) wasm (Trace.scalarPlan src entry mir wasm) ∧
      Reproduced compiler seed linux "compile" mir (elf.map UInt8.toNat) ∧
      Reproduced compiler seed rtl "compile" mir (verilog.map UInt8.toNat) ∧
      Reproduced compiler seed gpu "compile" mir (ptx.map UInt8.toNat)) ∧
    (∀ m ∈ wb.laws, Holds (Models (CAbi.context m.types)) m.body) ∧
    native.map Prod.fst = some answer ∧ moduleResult.map Bytes.encode = some answer ∧
    verilog.map UInt8.toNat = Verdict.deviceBytes .verilog e ∧
    ptx.map UInt8.toNat = Verdict.deviceBytes .ptx e ∧
    (TextBytes.rtl e.types e.body.code e.body.output e.out s.mem).map Bytes.encode = some answer ∧
    (TextBytes.runLane e.types e.body.code e.body.output count lane data old scratch pred).map
      Bytes.encode = some answer := by
  obtain ⟨mir,wired,seen,x⟩ := scalar_output trace host web
  obtain ⟨a,left,_,y⟩ := scalar_output trace board web
  obtain ⟨b,right,_,z⟩ := scalar_output trace device web
  have ha : a = mir := Option.some.inj (left.symm.trans wired)
  have hb : b = mir := Option.some.inj (right.symm.trans wired)
  subst a b
  exact ⟨⟨mir,wired,seen,x,y,z⟩,(Verdict.direct_sound web).2.2.1,
    four_targets cpu web circuit laneFile initial s typed count lane data old scratch pred active input⟩

#print axioms scalar_output
#print axioms scalar_targets
end Sator.OperaPipeline
