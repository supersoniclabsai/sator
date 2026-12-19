import OperaReview

/-! A separate reference is a single F64 kernel. Its parameter names
    need not match. Both definitions must independently reconstruct the
    same operation tree. The reference never enters the compiler. -/
namespace Sator.OperaPipeline.Portable
open FloatSource Machine.Primitive Binary64 WasmBytes

def matchesReference (src entry reference : String) (wasm : Data) : Bool :=
  match read [reference] [] with
  | .error _ => false
  | .ok spec =>
    match spec.defs with
    | [f] => f.decl.name == entry && checkWith (fun op => sourceGate op f) [src] entry wasm
    | _ => false

def Correspondence (src entry reference : String) (wasm : Data) : Prop :=
  ∃ book id f spec g op,
    read [src] [] = .ok book ∧ book.defs[(id : Nat)]? = some f ∧ f.decl.name = entry ∧
    read [reference] [] = .ok spec ∧ spec.defs = [g] ∧ g.decl.name = entry ∧
    (∃ a b, f.decl.args = [(a,64),(b,64)] ∧ a ≠ b ∧ f.body = .ret (expression op a b)) ∧
    (∃ a b, g.decl.args = [(a,64),(b,64)] ∧ a ≠ b ∧ g.body = .ret (expression op a b)) ∧
    ∀ x y : Bits,
      let args := [x.toNat,y.toNat]
      let z := eval op x y
      applyMethod book.defs f args = .ok z.toNat ∧
      applyMethod spec.defs g args = .ok z.toNat ∧
      Machine.runModule wasm entry args = some (.double (observe z))

theorem reference_sound {src entry reference : String} {wasm : Data}
    (ok : matchesReference src entry reference wasm) : Correspondence src entry reference wasm := by
  unfold matchesReference at ok
  split at ok
  · contradiction
  rename_i spec parsed
  split at ok
  · rename_i g single
    obtain ⟨name,checked⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨book,id,f,op,gate,source,root,named,_,_,expr,results⟩ := sound_with checked
    obtain ⟨_,a,b,params,ne,body⟩ := source_sound gate
    exact ⟨book,id,f,spec,g,op,source,root,named,parsed,single,beq_iff_eq.mp name,expr,
      ⟨a,b,params,ne,body⟩,fun x y =>
        ⟨(results x y).1,source_run _ _ _ _ _ params body ne x y,(results x y).2⟩⟩
  contradiction

def reviewReference (compiler : String) (seed : Data) (src entry reference : String)
    (wasm elf ptx verilog library : Data) : Bool :=
  matchesReference src entry reference wasm && review compiler seed src entry wasm elf ptx verilog library

theorem reviewReference_sound {compiler src entry reference : String} {seed wasm elf ptx verilog library : Data}
    (ok : reviewReference compiler seed src entry reference wasm elf ptx verilog library) :
    Correspondence src entry reference wasm ∧
    review compiler seed src entry wasm elf ptx verilog library ∧
    ∃ rom, rom ++ library = verilog ∧ Agreement src entry wasm elf ptx rom library := by
  obtain ⟨ref,accepted⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨rom,file,_,_,_,_,_,agree⟩ := review_sound accepted
  exact ⟨reference_sound ref,accepted,rom,file,agree⟩

/-- Connect both witnesses through the return of the same decoded Wasm.
    This avoids assuming either uniqueness of the parse witness or a
    single raw NaN payload at the device boundary. -/
theorem reference_results {compiler src entry reference : String} {seed wasm elf ptx verilog library : Data}
    (ok : reviewReference compiler seed src entry reference wasm elf ptx verilog library) :
    ∃ spec f board gpu,
      read [reference] [] = .ok spec ∧ spec.defs = [f] ∧ f.decl.name = entry ∧
      Circuit.build entry wasm = some board ∧ Circuit.wrapper entry board ++ library = verilog ∧
      Gpu.schedule entry wasm = some gpu ∧ Gpu.file entry gpu = some ptx ∧
      ∀ x y : Bits, ∃ z : Bits,
        let args := [x.toNat,y.toNat]
        applyMethod spec.defs f args = .ok z.toNat ∧
        Machine.runModule wasm entry args = some (.double (observe z)) ∧
        X64.run elf args = some (observe z) ∧ Gpu.run gpu args = some (observe z) ∧
        Circuit.run board args = some (observe z) := by
  obtain ⟨ref,_,rom,file,agree⟩ := reviewReference_sound ok
  obtain ⟨_,_,_,spec,f,op,_,_,_,parsed,single,name,_,_,referenceRun⟩ := ref
  obtain ⟨_,_,_,_,board,gpu,_,_,_,_,_,_,built,_,wrapper,scheduled,text,outputs⟩ := agree
  refine ⟨spec,f,board,gpu,parsed,single,name,built,wrapper.trans file,scheduled,text,?_⟩
  intro x y
  obtain ⟨_,specValue,wasmValue⟩ := referenceRun x y
  obtain ⟨_,web,cpu,lane,circuit,_⟩ := outputs x y
  have same := Machine.Value.double.inj (Option.some.inj (web.symm.trans wasmValue))
  exact ⟨eval op x y,specValue,wasmValue,cpu.trans (congrArg some same),
    lane.trans (congrArg some same),circuit.trans (congrArg some same)⟩

#print axioms reference_results
#print axioms reviewReference_sound
end Sator.OperaPipeline.Portable
