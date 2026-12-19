import OperaLinux

/-! Two independent direct reviews of the same input. Read actual Linux
    payload and Wasm module bytes. The GPU lane and combinational circuit
    here are operational models, without device code or board assumptions. -/
namespace Sator.OperaLinux
open Core Laws

theorem agreement {i : Verdict.Input} {eb wb : VerifySource.Book}
    {e w : VerifySource.Method} {elf wasm : List Nat}
    (linux : Verdict.DirectElf i eb e elf) (web : Verdict.Direct i wb w wasm)
    (initial : RegisterBytes.Initial) (s : Target.CPU)
    (typed : Models (CAbi.context e.types) s.mem)
    (count lane : Nat) (data old : Nat → W) (active : lane < count)
    (input : ∀ j < e.types.length, data (j * count + lane) = s.mem j) :
    let answer := Bytes.encode (result e.body s.mem)
    let raw := Certificate.machineBytes e.body
    let native := Native.run .stack e.body raw.length initial (elf.drop (area e.types)) s
    let moduleResult := WasmBytes.runModule (Verdict.bytes w.name) w.types w.body.code.length
      (WasmBytes.instructions w.body.code w.types.length w.body.output).length s.mem wasm
    native.map Prod.fst = some answer ∧ moduleResult.map Bytes.encode = some answer ∧
    Bytes.gpu e.body.code e.types.length e.body.output count lane data old = answer ∧
    Bytes.hardware e.body.code e.types.length e.body.output s.mem = answer := by
  obtain ⟨origin,entry,_,_,_,_,image⟩ := Verdict.elf_sound linux
  obtain ⟨source,selected,_,run⟩ := Verdict.direct_sound web
  have sameBook : eb = wb := Except.ok.inj (origin.symm.trans source)
  subst wb
  have sameRoot : e = w := Option.some.inj (entry.symm.trans selected)
  subst w
  have gate := linux.2.2.1
  simp only [Verdict.elfGate,Bool.and_eq_true] at gate
  obtain ⟨⟨⟨⟨⟨⟨_,types⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := gate
  obtain ⟨arity,Δ,check,ret⟩ := Certificate.evidence types
  have same : CAbiBytes.Agree (CAbi.context e.types) (Batch.column data count lane) s.mem := by
    intro j t known
    exact input j (List.getElem?_eq_some_iff.mp known).choose
  refine ⟨?_,?_,?_,?_⟩
  · exact congrArg (Option.map Prod.fst) (image.2 initial s typed)
  · rw [(run s.mem typed).1]; rfl
  · rw [Bytes.gpu,Batch.active _ _ _ _ _ _ _ active,result,arity]
    exact congrArg Bytes.encode (CAbiBytes.result_agrees same check ret)
  · rw [Bytes.hardware,Target.comb_correct _ _ _ Bytes.zero (Bytes.local_code check),result,arity]

end Sator.OperaLinux
