import OperaPortableScalar

/-! The law prover receives exactly the book returned by this gate.
    A compiler may supply artifact bytes, never proof scripts or a law list. -/
namespace Sator.OperaPipeline.Portable
open Core Laws OperaLinux WasmBytes

def scalarGates (compiler : String) (seed : Data) (src entry : String)
    (contracts : List String) (wasm elf ptx verilog : Data) (book : VerifySource.Book)
    (root : VerifySource.Method) : Bool :=
  Verdict.directGate book root wasm && Verdict.elfGate book root elf &&
    Verdict.deviceGate .ptx book root ptx && Verdict.deviceGate .verilog book root verilog &&
    traceOK (Trace.scalar compiler seed src entry contracts wasm) &&
    traceOK (scalarDevice .elf compiler seed src entry contracts elf) &&
    traceOK (scalarDevice .ptx compiler seed src entry contracts ptx) &&
    traceOK (scalarDevice .rtl compiler seed src entry contracts verilog)

def reviewScalar (compiler : String) (seed : Data) (src entry : String)
    (contracts : List String) (wasm elf ptx verilog : Data) :
    Option (VerifySource.Book × VerifySource.Method) :=
  match VerifySource.read [src] contracts with
  | .error _ => none
  | .ok book =>
    match book.defs.find? (·.name == entry) with
    | none => none
    | some root =>
      if scalarGates compiler seed src entry contracts wasm elf ptx verilog book root
      then some (book,root)
      else none

private theorem origin {compiler src entry : String} {seed wasm elf ptx verilog : Data}
    {contracts : List String} {book : VerifySource.Book} {root : VerifySource.Method}
    (ok : reviewScalar compiler seed src entry contracts wasm elf ptx verilog = some (book,root))
    : VerifySource.read [src] contracts = .ok book ∧
      book.defs.find? (·.name == entry) = some root ∧
      scalarGates compiler seed src entry contracts wasm elf ptx verilog book root := by
  unfold reviewScalar at ok
  split at ok
  · contradiction
  rename_i b source
  split at ok
  · contradiction
  rename_i m selected
  split at ok
  case isFalse => contradiction
  rename_i gates
  cases ok
  exact ⟨source,selected,gates⟩

theorem reviewScalar_sound {compiler src entry : String} {seed wasm elf ptx verilog : Data}
    {contracts : List String} {book : VerifySource.Book} {root : VerifySource.Method}
    (ok : reviewScalar compiler seed src entry contracts wasm elf ptx verilog = some (book,root))
    (laws : Evidence (book.laws.map Verdict.claim)) :
    VerifySource.read [src] contracts = .ok book ∧
    book.defs.find? (·.name == entry) = some root ∧
    (∀ m ∈ book.laws, Holds (Models (CAbi.context m.types)) m.body) ∧
    (∃ mir, wire root = some mir ∧
      Emission compiler seed src ("scalar:" ++ entry) wasm (Trace.scalarPlan src entry mir wasm) ∧
      Emission compiler seed src ("elf:" ++ entry) elf (scalarPlanFor .elf src entry mir elf) ∧
      Emission compiler seed src ("rtl:" ++ entry) verilog (scalarPlanFor .rtl src entry mir verilog) ∧
      Emission compiler seed src ("ptx:" ++ entry) ptx (scalarPlanFor .ptx src entry mir ptx)) ∧
    ∀ (initial : RegisterBytes.Initial) (s : Sator.Target.CPU),
      Models (CAbi.context root.types) s.mem →
      ∀ (count lane : Nat) (data old scratch : Nat → W) (pred : Bool), lane < count →
      (∀ j < root.types.length, data (j * count + lane) = s.mem j) →
      let answer := Bytes.encode (result root.body s.mem)
      let raw := Certificate.machineBytes root.body
      let native := Native.run .stack root.body raw.length initial (elf.drop (area root.types)) s
      let moduleResult := WasmBytes.runModule (Verdict.bytes root.name) root.types root.body.code.length
        (WasmBytes.instructions root.body.code root.types.length root.body.output).length s.mem wasm
      native.map Prod.fst = some answer ∧ moduleResult.map Bytes.encode = some answer ∧
      verilog = Verdict.deviceBytes .verilog root ∧ ptx = Verdict.deviceBytes .ptx root ∧
      (TextBytes.rtl root.types root.body.code root.body.output root.out s.mem).map Bytes.encode = some answer ∧
      (TextBytes.runLane root.types root.body.code root.body.output count lane data old scratch pred).map
        Bytes.encode = some answer := by
  obtain ⟨source,selected,gates⟩ := origin ok
  simp only [scalarGates,Bool.and_eq_true] at gates
  obtain ⟨⟨⟨⟨⟨⟨⟨web,cpu⟩,gpu⟩,rtl⟩,compiled⟩,host⟩,device⟩,board⟩ := gates
  have direct : Verdict.Direct ⟨[src],contracts,entry⟩ book root wasm := ⟨source,selected,web,laws⟩
  have trace := traceOK_ok compiled
  obtain ⟨mir,wired,seen,x⟩ := scalar_emission trace (traceOK_ok host) direct
  obtain ⟨a,left,_,y⟩ := scalar_emission trace (traceOK_ok board) direct
  obtain ⟨b,right,_,z⟩ := scalar_emission trace (traceOK_ok device) direct
  have ha : a = mir := Option.some.inj (left.symm.trans wired)
  have hb : b = mir := Option.some.inj (right.symm.trans wired)
  subst a b
  refine ⟨source,selected,(Verdict.direct_sound direct).2.2.1,⟨mir,wired,seen,x,y,z⟩,?_⟩
  have linux : Verdict.DirectElf ⟨[src],contracts,entry⟩ book root elf := ⟨source,selected,cpu,laws⟩
  have circuit : Verdict.DirectDevice .verilog ⟨[src],contracts,entry⟩ book root verilog :=
    ⟨source,selected,rtl,laws⟩
  have lane : Verdict.DirectDevice .ptx ⟨[src],contracts,entry⟩ book root ptx :=
    ⟨source,selected,gpu,laws⟩
  exact four_targets linux direct circuit lane

#print axioms reviewScalar_sound
end Sator.OperaPipeline.Portable
