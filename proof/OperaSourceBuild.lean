import KernelCompiler

/-! Reconstruct both compiler and output from SATOR source alone.
    Compute the self-image once and run four fresh invocations of the
    same translated methods, without decoding a supplied Wasm file. -/
namespace Sator.OperaPipeline.Portable
open KernelSource KernelSource.Web KernelSource.Web.Machine WasmBytes
open KernelSource.Web.Machine.Compilation

/-- No compiler bytes, contracts, output or observations as input. -/
def fromSource (compiler src : String) : Option (Data × (String → Option Data)) := do
  let .ok ds := KernelSource.read compiler | none
  let id ← ds.findIdx? (·.name == "compile")
  let .ok methods := translate ds ds | none
  let seed ← invoke methods id (request compiler "compile") budget
  return (seed,fun name => invoke methods id (request src name) budget)

theorem reconstruct {compiler src name : String} {seed file : Data}
    (ok : Generates compiler seed src name file) :
    ∃ emit, fromSource compiler src = some (seed,emit) ∧ emit name = some file := by
  obtain ⟨ds,methods,id,source,entry,linked,_,_,self,run⟩ := ok
  have translated : translate ds ds = .ok methods := by
    suffices ∀ decls ms, Linked ds decls ms → translate ds decls = .ok ms from this _ _ linked
    intro decls ms h
    induction h with
    | nil => rfl
    | cons head _ ih => simp [translate,head,ih]
  exact ⟨fun key => invoke methods id (request src key) budget,
    by simp [fromSource,source,entry,translated,self],run⟩

theorem unique_emission {compiler src name : String} {a b x y : Data}
    (left : Generates compiler a src name x) (right : Generates compiler b src name y) :
    a = b ∧ x = y := by
  obtain ⟨f,hf,l⟩ := reconstruct left
  obtain ⟨g,hg,r⟩ := reconstruct right
  obtain ⟨same,equal⟩ := Prod.mk.inj (Option.some.inj (hf.symm.trans hg))
  subst g
  exact ⟨same,Option.some.inj (l.symm.trans r)⟩

theorem emitted {compiler src name : String} {seed file : Data} {emit : String → Option Data}
    (loaded : fromSource compiler src = some (seed,emit))
    (ok : Generates compiler seed src name file) : emit name = some file := by
  obtain ⟨f,hf,run⟩ := reconstruct ok
  cases (Prod.mk.inj (Option.some.inj (loaded.symm.trans hf))).2
  exact run

/-- One deterministic computation produces the compiler and all four files.
    The library suffix is part of the reviewed configuration. -/
def rebuildFiles (compiler src entry : String) (fp : Bool) (library : Data) :
    Option (Data × Data × Data × Data × Data) := do
  let suffix := if fp then "64:" else ":"
  let (seed,emit) ← fromSource compiler src
  let web ← emit ((if fp then "binary64:" else "scalar:") ++ entry)
  let elf ← emit ("elf" ++ suffix ++ entry)
  let ptx ← emit ("ptx" ++ suffix ++ entry)
  let rom ← emit ("rtl" ++ suffix ++ entry)
  return (seed,web,elf,ptx,rom ++ library)

#print axioms unique_emission
#print axioms emitted
end Sator.OperaPipeline.Portable
