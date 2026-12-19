import OperaReference
import FloatLawCheck

/-! Universal laws and optional reference review share the exact
    immutable source, intermediate Wasm and portable compiler inputs. -/
namespace Sator.OperaPipeline.Portable
open FloatSource Binary64 WasmBytes

def reviewLaws (compiler : String) (seed : Data) (src entry : String) (contracts : List String)
    (reference : Option String) (wasm elf ptx verilog library : Data) : Option Nat := do
  let count ← ExactLaw.certify src entry contracts wasm
  guard (reference.all (fun ref => matchesReference src entry ref wasm))
  guard (review compiler seed src entry wasm elf ptx verilog library)
  return count

theorem reviewLaws_sound {compiler src entry : String} {contracts : List String}
    {reference : Option String} {seed wasm elf ptx verilog library : Data} {count : Nat}
    (ok : reviewLaws compiler seed src entry contracts reference wasm elf ptx verilog library = some count) :
    ExactLaw.Certified src entry contracts wasm count ∧
    (∀ ref, reference = some ref → Correspondence src entry ref wasm) ∧
    review compiler seed src entry wasm elf ptx verilog library ∧
    ∃ rom, rom ++ library = verilog ∧ Agreement src entry wasm elf ptx rom library := by
  unfold reviewLaws at ok
  cases clauses : ExactLaw.certify src entry contracts wasm with
  | none => simp [clauses] at ok
  | some n =>
    simp only [clauses,Option.bind_eq_bind,Option.bind_some,guard,Option.pure_def] at ok
    split at ok
    all_goals try contradiction
    rename_i matchesRef
    split at ok
    all_goals try contradiction
    rename_i accepted
    cases ok
    obtain ⟨rom,file,_,_,_,_,_,agree⟩ := review_sound accepted
    refine ⟨ExactLaw.certify_sound clauses,?_,accepted,rom,file,agree⟩
    intro ref h
    subst reference
    exact reference_sound matchesRef

/-- Every checked law holds under the actual source interpreter for
    every input pair. Join the machine proofs at the shared Wasm return. -/
theorem law_results {compiler src entry : String} {contracts : List String}
    {reference : Option String} {seed wasm elf ptx verilog library : Data} {count : Nat}
    (ok : reviewLaws compiler seed src entry contracts reference wasm elf ptx verilog library = some count) :
    ∃ book id f board gpu, read [src] contracts = .ok book ∧ book.defs[(id : Nat)]? = some f ∧
      f.decl.name = entry ∧ book.laws.length = count ∧ count > 0 ∧
      Circuit.build entry wasm = some board ∧ Circuit.wrapper entry board ++ library = verilog ∧
      Gpu.schedule entry wasm = some gpu ∧ Gpu.file entry gpu = some ptx ∧
      ∀ x y : Bits, ∃ z : Bits,
        let args := [x.toNat,y.toNat]
        applyMethod book.defs f args = .ok z.toNat ∧
        (∀ clause ∈ book.laws, holds book f args clause ∧ applyMethod book.defs clause args = .ok 1) ∧
        Machine.runModule wasm entry args = some (.double (observe z)) ∧
        X64.run elf args = some (observe z) ∧ Gpu.run gpu args = some (observe z) ∧
        Circuit.run board args = some (observe z) ∧
        ∀ n lane data old, lane < n → data lane = x → data (n+lane) = y →
          Gpu.laneResult entry wasm ptx n data old lane = some (observe z) := by
  obtain ⟨cert,_,_,rom,file,agree⟩ := reviewLaws_sound ok
  obtain ⟨book,id,f,op,parsed,root,name,_,length,positive,certified⟩ := cert
  obtain ⟨_,_,_,_,board,gpu,_,_,_,_,_,_,built,_,wrapper,scheduled,text,outputs⟩ := agree
  refine ⟨book,id,f,board,gpu,parsed,root,name,length,positive,built,wrapper.trans file,scheduled,text,?_⟩
  intro x y
  obtain ⟨result,wasmValue,laws⟩ := certified x y
  obtain ⟨_,web,cpu,device,circuit,batch⟩ := outputs x y
  have same := Machine.Value.double.inj (Option.some.inj (web.symm.trans wasmValue))
  refine ⟨Machine.Primitive.eval op x y,result,laws,wasmValue,cpu.trans (congrArg some same),
    device.trans (congrArg some same),circuit.trans (congrArg some same),?_⟩
  intro n lane data old active a b
  exact (batch n lane data old active a b).trans (congrArg some same)

#print axioms reviewLaws_sound
#print axioms law_results
end Sator.OperaPipeline.Portable
