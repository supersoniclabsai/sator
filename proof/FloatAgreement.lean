import FloatElf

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

/-- Three independent receipts. Exact Rust text and the CPU observation,
    decoded Wasm, PTX register execution and circuit ROM agree at this input. -/
theorem four_targets {r : Request} {runtime cpu device board : String} {d : Bundle}
    {a b c : Candidate} {rustWasm gpuWasm rtlWasm ptx library rtl : Data}
    (rust : Accepted runtime r d a cpu) (bytes : Web.checkBytes a rustWasm)
    (gpu : Gpu.Direct r b device gpuWasm ptx)
    (hw : Circuit.Direct library r c board rtlWasm rtl) :
    a = b ∧ b = c ∧ rustWasm = gpuWasm ∧ gpuWasm = rtlWasm ∧
    d.tree = schedule r.name b.program ∧ d.moduleText = artifact runtime b.program b.entry b.id ∧
    applyMethod b.program.defs b.entry b.args = .ok b.value ∧
    Machine.reported b.entry.decl.ret cpu = some (Machine.expected b) ∧
    Machine.reported b.entry.decl.ret device = some (Machine.expected b) ∧
    Machine.reported b.entry.decl.ret board = some (Machine.expected b) ∧
    Machine.runModule rustWasm r.name b.args = some (Machine.expected b) ∧
    (∀ l ∈ b.program.laws, l.decl.args.map Prod.snd = b.entry.decl.args.map Prod.snd ∧
      applyMethod b.program.defs l b.args = .ok 1) ∧
    (∃ p, Gpu.schedule r.name gpuWasm = some p ∧ Gpu.file r.name p = some ptx ∧
      Gpu.run p b.args = some (Gpu.raw (Machine.expected b))) ∧
    ∃ h, Circuit.build r.name rtlWasm = some h ∧ Circuit.wrapper r.name h ++ library = rtl ∧
      Circuit.run h b.args = some (Gpu.raw (Machine.expected b)) := by
  obtain ⟨ab,images,_,_,tree,code,value,host,gpuReport,vm,laws,regs⟩ := agreement rust bytes gpu
  have same : b = c := Except.ok.inj (gpu.1.1.symm.trans hw.1.1)
  subst c
  obtain ⟨_,_,moduleEq,_,_,hwReport,_,rom⟩ := Circuit.sound hw
  have first := (Gpu.sound gpu).2.2.1
  exact ⟨ab,rfl,images,Option.some.inj (first.symm.trans moduleEq),
    tree,code,value,host,gpuReport,hwReport,vm,laws,regs,rom⟩

#print axioms four_targets
/-- All four SATOR outputs for the same request, even when checked
    independently. ELF and RTL must encode the very same flat program. -/
theorem standalone_targets {r : Request} {host device board : String}
    {a b c : Candidate} {cpuWasm gpuWasm rtlWasm elf ptx library rtl : Data}
    (cpu : Native.Direct r a host cpuWasm elf)
    (gpu : Gpu.Direct r b device gpuWasm ptx)
    (hw : Circuit.Direct library r c board rtlWasm rtl) :
    a = b ∧ b = c ∧ cpuWasm = gpuWasm ∧ gpuWasm = rtlWasm ∧
    applyMethod a.program.defs a.entry a.args = .ok a.value ∧
    Machine.runModule cpuWasm r.name a.args = some (Machine.expected a) ∧
    Machine.reported a.entry.decl.ret host = some (Machine.expected a) ∧
    Machine.reported a.entry.decl.ret device = some (Machine.expected a) ∧
    Machine.reported a.entry.decl.ret board = some (Machine.expected a) ∧
    (∀ l ∈ a.program.laws, l.decl.args.map Prod.snd = a.entry.decl.args.map Prod.snd ∧
      applyMethod a.program.defs l a.args = .ok 1) ∧
    (∃ p, Gpu.schedule r.name cpuWasm = some p ∧ Gpu.file r.name p = some ptx ∧
      Gpu.run p a.args = some (Gpu.raw (Machine.expected a))) ∧
    ∃ p, Circuit.build r.name cpuWasm = some p ∧ Native.file p = some elf ∧
      Circuit.wrapper r.name p ++ library = rtl ∧
      Circuit.run p a.args = some (Gpu.raw (Machine.expected a)) ∧
      X64.run elf a.args = some (Gpu.raw (Machine.expected a)) := by
  have ab : a = b := Except.ok.inj (cpu.1.1.symm.trans gpu.1.1)
  have ac : a = c := Except.ok.inj (cpu.1.1.symm.trans hw.1.1)
  subst b
  subst c
  obtain ⟨_,_,x,value,vm,obs,laws,p,plan,file,run⟩ := Native.sound cpu
  obtain ⟨_,_,y,_,_,gpuObs,_,regs⟩ := Gpu.sound gpu
  obtain ⟨_,_,z,_,_,hwObs,_,q,other,wrapper,_⟩ := Circuit.sound hw
  have xy := Option.some.inj (x.symm.trans y)
  have xz := Option.some.inj (x.symm.trans z)
  subst gpuWasm
  subst rtlWasm
  have pq := Option.some.inj (plan.symm.trans other)
  subst q
  exact ⟨rfl,rfl,rfl,rfl,value,vm,obs,gpuObs,hwObs,laws,regs,p,plan,file,wrapper,run⟩

#print axioms standalone_targets
end Sator.FloatSource
