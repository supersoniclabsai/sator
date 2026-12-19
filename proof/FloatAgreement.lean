import FloatPtxFile

/-! Compose a Rust bundle review and an independent SATOR PTX review.
    The two producers may supply different candidates, intermediate bytes
    and spellings of the observed value. Only the request is shared. -/
namespace Sator.FloatSource
open WasmBytes

theorem agreement {r : Request} {runtime cpu device : String} {d : Bundle}
    {a b : Candidate} {rustWasm satorWasm image : Data}
    (rust : Accepted runtime r d a cpu) (bytes : Web.checkBytes a rustWasm)
    (gpu : Gpu.Direct r b device satorWasm image) :
    a = b ∧ rustWasm = satorWasm ∧
    d.sources = frame r.sources ∧ d.contracts = frame r.contracts ∧
    d.tree = schedule r.name b.program ∧
    d.moduleText = artifact runtime b.program b.entry b.id ∧
    applyMethod b.program.defs b.entry b.args = .ok b.value ∧
    Machine.reported b.entry.decl.ret cpu = some (Machine.expected b) ∧
    Machine.reported b.entry.decl.ret device = some (Machine.expected b) ∧
    Machine.runModule rustWasm r.name b.args = some (Machine.expected b) ∧
    (∀ l ∈ b.program.laws, l.decl.args.map Prod.snd = b.entry.decl.args.map Prod.snd ∧
      applyMethod b.program.defs l b.args = .ok 1) ∧
    ∃ p, Gpu.schedule r.name satorWasm = some p ∧ Gpu.file r.name p = some image ∧
      Gpu.run p b.args = some (Gpu.raw (Machine.expected b)) := by
  have same : a = b := Except.ok.inj (rust.1.symm.trans gpu.1.1)
  subst a
  have fixed := Machine.bundle_direct rust bytes
  have eq : rustWasm = satorWasm := Option.some.inj
    ((beq_iff_eq.mp bytes).symm.trans (beq_iff_eq.mp gpu.1.2.2.2.2))
  subst rustWasm
  obtain ⟨_,_,_,_,source,contracts,tree,code,_⟩ := accepted_sound rust
  obtain ⟨_,_,_,_,_,cpuValue,_⟩ := Machine.run_sound fixed gpu.2.1
  obtain ⟨_,_,_,value,vm,deviceValue,laws,ptx⟩ := Gpu.sound gpu
  exact ⟨rfl,rfl,source,contracts,tree,code,value,cpuValue,deviceValue,vm,laws,ptx⟩

#print axioms agreement
end Sator.FloatSource
