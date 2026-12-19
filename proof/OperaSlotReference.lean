import OperaSlotLaws

/-! Review a straight-line application against an independently supplied
    reference even when the reviewer provides no separate law file. -/
namespace Sator.OperaPipeline.Portable
open FloatSource Binary64 WasmBytes

def reviewSlotReference (compiler : String) (seed : Data) (src entry ref : String)
    (web elf ptx verilog library : Data) : Bool :=
  match read [src] [] with
  | .error _ => false
  | .ok book =>
    let id := book.defs.findIdx (·.decl.name == entry)
    match book.defs[id]? with
    | none => false
    | some f =>
      match Bindings.normalize f with
      | none => false
      | some e =>
        f.decl.name == entry && Web.image book entry id == some web &&
        Slots.check entry web (slotTargets entry (some ref) web elf ptx verilog library) e &&
        slotTrace compiler seed src entry web elf ptx verilog library

theorem reviewSlotReference_sound {compiler src entry ref : String}
    {seed web elf ptx verilog library : Data}
    (ok : reviewSlotReference compiler seed src entry ref web elf ptx verilog library) :
    slotTrace compiler seed src entry web elf ptx verilog library ∧
    ∃ book id f spec g e, read [src] [] = .ok book ∧ book.defs[(id : Nat)]? = some f ∧
      f.decl.name = entry ∧ Web.image book entry id = some web ∧
      read [ref] [] = .ok spec ∧ spec.defs = [g] ∧ g.decl.name = entry ∧
      ∀ x y : Bits,
        let args := [x.toNat,y.toNat]
        let z := Machine.Formula.value x y e
        applyMethod book.defs f args = .ok z.toNat ∧
        applyMethod spec.defs g args = .ok z.toNat ∧
        Machine.runModule web entry args = some (.double (observe z)) ∧
        ExactLaw.executes entry web x y (observe z) (.elf elf) ∧
        ExactLaw.executes entry web x y (observe z) (.ptx ptx) ∧
        ExactLaw.executes entry web x y (observe z) (.verilog library verilog) := by
  unfold reviewSlotReference at ok
  split at ok <;> try contradiction
  rename_i book parsed
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i f root
  split at ok <;> try contradiction
  rename_i e norm
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨name,image⟩,checked⟩,trace⟩ := ok
  obtain ⟨_,_,_,_,_,bound,size,ran,accepted⟩ := Slots.layout checked
  simp only [slotTargets,Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨reference,cpu⟩,gpu⟩,board⟩ := accepted
  obtain ⟨spec,g,readRef,single,named,runRef⟩ := slotReference_sound reference ran ref rfl
  refine ⟨trace,book,_,f,spec,g,e,parsed,root,name,image,readRef,single,named,?_⟩
  intro x y
  have wasm := Slots.file_run checked x y
  exact ⟨Bindings.source norm _ x y,runRef x y,wasm,ExactLaw.local_exec cpu bound size ran x y wasm,
    ExactLaw.local_exec gpu bound size ran x y wasm,ExactLaw.local_exec board bound size ran x y wasm⟩

#print axioms reviewSlotReference_sound
end Sator.OperaPipeline.Portable
