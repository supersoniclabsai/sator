import OperaScalarReview
import OperaCallReview
import OperaSlotReference

import OperaSourceBuild

/-! Accepted files are determined by reviewed sources, entry, mode and RTL library.
    The proof or observed invocation can affect acceptance but cannot select bytes. -/
namespace Sator.OperaPipeline.Portable
open WasmBytes KernelSource.Web.Machine.Compilation

open Laws in
theorem rebuild_scalar {compiler src entry : String} {seed wasm elf ptx verilog : Data}
    {contracts : List String} {book : VerifySource.Book} {root : VerifySource.Method}
    (ok : reviewScalar compiler seed src entry contracts wasm elf ptx verilog = some (book,root))
    (laws : Evidence (book.laws.map Verdict.claim)) :
    rebuildFiles compiler src entry false [] = some (seed,wasm,elf,ptx,verilog) := by
  obtain ⟨_,_,_,⟨_,_,web,cpu,rtl,gpu⟩,_⟩ := reviewScalar_sound ok laws
  obtain ⟨emit,loaded,ran⟩ := reconstruct web.1
  simp [rebuildFiles,loaded,ran,emitted loaded cpu.1,emitted loaded gpu.1,emitted loaded rtl.1]

private theorem rebuild_fp {compiler src entry : String} {seed wasm elf ptx rom library : Data}
    (web : Generates compiler seed src ("binary64:" ++ entry) wasm)
    (cpu : Generates compiler seed src ("elf64:" ++ entry) elf)
    (gpu : Generates compiler seed src ("ptx64:" ++ entry) ptx)
    (rtl : Generates compiler seed src ("rtl64:" ++ entry) rom) :
    rebuildFiles compiler src entry true library = some (seed,wasm,elf,ptx,rom ++ library) := by
  obtain ⟨emit,loaded,ran⟩ := reconstruct web
  simp [rebuildFiles,loaded,ran,emitted loaded cpu,emitted loaded gpu,emitted loaded rtl]

theorem rebuild_call {compiler src entry out : String} {contracts inputs : List String}
    {seed wasm elf ptx verilog library : Data} {c : FloatSource.Candidate}
    (ok : reviewCall compiler seed src entry out contracts inputs wasm elf ptx verilog library = some c) :
    rebuildFiles compiler src entry true library = some (seed,wasm,elf,ptx,verilog) := by
  obtain ⟨_,_,_,_,_,file,web,cpu,gpu,rtl,_⟩ := reviewCall_sound ok
  rw [← file]
  exact rebuild_fp web.1 cpu.1 gpu.1 rtl.1

theorem rebuild_universal {compiler src entry : String} {seed wasm elf ptx verilog library : Data}
    (ok : review compiler seed src entry wasm elf ptx verilog library) :
    rebuildFiles compiler src entry true library = some (seed,wasm,elf,ptx,verilog) := by
  obtain ⟨_,file,web,_,cpu,gpu,rtl,_⟩ := review_sound ok
  rw [← file]
  exact rebuild_fp web cpu.1 gpu.1 rtl.1

/-- A reference can veto a build but cannot supply different bytes.
    The deterministic rebuild is independent of the specification. -/
theorem rebuild_reference {compiler src entry ref : String} {seed wasm elf ptx verilog library : Data}
    (ok : reviewReference compiler seed src entry ref wasm elf ptx verilog library) :
    rebuildFiles compiler src entry true library = some (seed,wasm,elf,ptx,verilog) :=
  rebuild_universal (reviewReference_sound ok).2.1

theorem rebuild_laws {compiler src entry : String} {contracts : List String} {ref : Option String}
    {seed wasm elf ptx verilog library : Data} {count : Nat}
    (ok : reviewLaws compiler seed src entry contracts ref wasm elf ptx verilog library = some count) :
    rebuildFiles compiler src entry true library = some (seed,wasm,elf,ptx,verilog) :=
  rebuild_universal (reviewLaws_sound ok).2.2.1

theorem rebuild_slots {compiler src entry : String} {contracts : List String} {ref : Option String}
    {seed wasm elf ptx verilog library : Data} {count : Nat}
    (ok : reviewSlots compiler seed src entry contracts ref wasm elf ptx verilog library = some count) :
    rebuildFiles compiler src entry true library = some (seed,wasm,elf,ptx,verilog) := by
  obtain ⟨_,file,web,_,cpu,gpu,rtl⟩ := slotTrace_sound (reviewSlots_sound ok).1
  rw [← file]
  exact rebuild_fp web cpu.1 gpu.1 rtl.1

theorem rebuild_slot_reference {compiler src entry ref : String}
    {seed wasm elf ptx verilog library : Data}
    (ok : reviewSlotReference compiler seed src entry ref wasm elf ptx verilog library) :
    rebuildFiles compiler src entry true library = some (seed,wasm,elf,ptx,verilog) := by
  obtain ⟨_,file,web,_,cpu,gpu,rtl⟩ := slotTrace_sound (reviewSlotReference_sound ok).1
  rw [← file]
  exact rebuild_fp web cpu.1 gpu.1 rtl.1

theorem reference_independent {compiler src entry ref other : String} {a w e p v b x y z r library : Data}
    (first : reviewReference compiler a src entry ref w e p v library)
    (second : reviewReference compiler b src entry other x y z r library) :
    (a,w,e,p,v) = (b,x,y,z,r) :=
  Option.some.inj ((rebuild_reference first).symm.trans (rebuild_reference second))

/-- An observation cannot select another compiler or any other bytes
    for a program that also passes universal review. -/
theorem call_matches_universal {compiler src entry out : String} {contracts inputs : List String}
    {a w e p v b x y z r library : Data} {c : FloatSource.Candidate}
    (call : reviewCall compiler a src entry out contracts inputs w e p v library = some c)
    (universal : review compiler b src entry x y z r library) :
    (a,w,e,p,v) = (b,x,y,z,r) :=
  Option.some.inj ((rebuild_call call).symm.trans (rebuild_universal universal))

#print axioms rebuild_slot_reference
#print axioms rebuild_slots
#print axioms rebuild_laws
#print axioms rebuild_reference
#print axioms reference_independent
#print axioms rebuild_scalar
#print axioms rebuild_call
#print axioms rebuild_universal
#print axioms call_matches_universal
end Sator.OperaPipeline.Portable
