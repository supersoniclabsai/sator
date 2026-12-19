import OperaPipeline
import Verdict
import FloatElf

/-! Compose the two isolated stages on the same source, contracts and raw
    module. The launcher must preserve those values across the I/O boundary. -/
namespace Sator.OperaPipeline
open Core Laws

theorem scalar_application {reader writer src entry : String} {contracts : List String}
    {bytes : List UInt8} {book : VerifySource.Book} {root : VerifySource.Method}
    (compiled : build reader (some writer) src entry contracts = .ok bytes)
    (checked : Verdict.Direct ⟨[src],contracts,entry⟩ book root (bytes.map UInt8.toNat)) :
    (∃ mir, Ran reader "lower_linked" (KernelSource.Web.Machine.request src entry) mir ∧
      wire root = some mir ∧ Ran writer "compile" mir (bytes.map UInt8.toNat)) ∧
    (∀ m ∈ book.laws, Holds (Models (CAbi.context m.types)) m.body) ∧
    ∀ ρ, Models (CAbi.context root.types) ρ →
      WasmBytes.runModule (Verdict.bytes root.name) root.types root.body.code.length
        (WasmBytes.instructions root.body.code root.types.length root.body.output).length
        ρ (bytes.map UInt8.toNat) = some (result root.body ρ) ∧
      Well root.out (result root.body ρ) := by
  have h : linked reader writer src entry contracts = .ok (bytes.map UInt8.toNat) :=
    build_sound compiled
  obtain ⟨other,m,mir,origin,found,run⟩ := linked_sound h
  obtain ⟨source,selected,valid⟩ := Verdict.direct_sound checked
  have eq : other = book := Except.ok.inj (origin.symm.trans source)
  subst other
  have same : m = root := Option.some.inj (found.symm.trans selected)
  subst m
  exact ⟨⟨mir,run⟩,valid⟩

theorem linux_application {reader writer src entry : String} {contracts : List String}
    {bytes : List UInt8} {book : VerifySource.Book} {root : VerifySource.Method}
    (compiled : build reader (some writer) src entry contracts = .ok bytes)
    (checked : Verdict.DirectElf ⟨[src],contracts,entry⟩ book root (bytes.map UInt8.toNat)) :
    (∃ mir, Ran reader "lower_linked" (KernelSource.Web.Machine.request src entry) mir ∧
      wire root = some mir ∧ Ran writer "compile" mir (bytes.map UInt8.toNat)) ∧
    (∀ m ∈ book.laws, Holds (Models (CAbi.context m.types)) m.body) ∧
    Verdict.LinuxImage root (bytes.map UInt8.toNat) := by
  have h : linked reader writer src entry contracts = .ok (bytes.map UInt8.toNat) :=
    build_sound compiled
  obtain ⟨other,m,mir,origin,found,run⟩ := linked_sound h
  obtain ⟨source,selected,valid⟩ := Verdict.elf_sound checked
  have eq : other = book := Except.ok.inj (origin.symm.trans source)
  subst other
  have same : m = root := Option.some.inj (found.symm.trans selected)
  subst m
  exact ⟨⟨mir,run⟩,valid⟩

theorem device_application {target : Verdict.Device} {reader writer src entry : String} {contracts : List String}
    {bytes : List UInt8} {book : VerifySource.Book} {root : VerifySource.Method}
    (compiled : build reader (some writer) src entry contracts = .ok bytes)
    (checked : Verdict.DirectDevice target ⟨[src],contracts,entry⟩ book root (bytes.map UInt8.toNat)) :
    (∃ mir, Ran reader "lower_linked" (KernelSource.Web.Machine.request src entry) mir ∧
      wire root = some mir ∧ Ran writer "compile" mir (bytes.map UInt8.toNat)) ∧
    (∀ m ∈ book.laws, Holds (Models (CAbi.context m.types)) m.body) ∧
    Verdict.DeviceImage target root (bytes.map UInt8.toNat) := by
  have h : linked reader writer src entry contracts = .ok (bytes.map UInt8.toNat) :=
    build_sound compiled
  obtain ⟨other,m,mir,origin,found,run⟩ := linked_sound h
  obtain ⟨source,selected,valid⟩ := Verdict.device_sound checked
  have eq : other = book := Except.ok.inj (origin.symm.trans source)
  subst other
  have same : m = root := Option.some.inj (found.symm.trans selected)
  subst m
  exact ⟨⟨mir,run⟩,valid⟩

open FloatSource in
theorem binary64_application {reader src entry out : String} {contracts inputs : List String}
    {bytes : List UInt8} {c : Candidate}
    (compiled : build reader none src entry contracts = .ok bytes)
    (checked : Web.Direct ⟨[src],contracts,entry,inputs⟩ c out (bytes.map UInt8.toNat))
    (vm : Machine.agrees c (bytes.map UInt8.toNat)) :
    Ran reader "lower64" (KernelSource.Web.Machine.request src entry) (bytes.map UInt8.toNat) ∧
    read [src] contracts = .ok c.program ∧ arguments c.entry inputs = some c.args ∧
    Web.image c.program entry c.id = some (bytes.map UInt8.toNat) ∧
    applyMethod c.program.defs c.entry c.args = .ok c.value ∧
    Machine.runModule (bytes.map UInt8.toNat) entry c.args = some (Machine.expected c) ∧
    Machine.reported c.entry.decl.ret out = some (Machine.expected c) ∧
    ∀ l ∈ c.program.laws, l.decl.args.map Prod.snd = c.entry.decl.args.map Prod.snd ∧
      applyMethod c.program.defs l c.args = .ok 1 :=
  ⟨build_sound compiled,Machine.run_sound checked vm⟩

open FloatSource in
theorem gpu_application {reader writer src entry out : String} {contracts inputs : List String}
    {wasm image : List UInt8} {c : Candidate}
    (compiled : gpu reader writer src entry contracts = .ok (wasm,image))
    (checked : Gpu.Direct ⟨[src],contracts,entry,inputs⟩ c out
      (wasm.map UInt8.toNat) (image.map UInt8.toNat)) :
    (Ran reader "lower64" (KernelSource.Web.Machine.request src entry) (wasm.map UInt8.toNat) ∧
      Ran writer "compile" (wasm.map UInt8.toNat) (image.map UInt8.toNat)) ∧
    read [src] contracts = .ok c.program ∧ arguments c.entry inputs = some c.args ∧
    Web.image c.program entry c.id = some (wasm.map UInt8.toNat) ∧
    applyMethod c.program.defs c.entry c.args = .ok c.value ∧
    Machine.runModule (wasm.map UInt8.toNat) entry c.args = some (Machine.expected c) ∧
    Machine.reported c.entry.decl.ret out = some (Machine.expected c) ∧
    (∀ l ∈ c.program.laws, l.decl.args.map Prod.snd = c.entry.decl.args.map Prod.snd ∧
      applyMethod c.program.defs l c.args = .ok 1) ∧
    ∃ p, Gpu.schedule entry (wasm.map UInt8.toNat) = some p ∧
      Gpu.file entry p = some (image.map UInt8.toNat) ∧
      Gpu.run p c.args = some (Gpu.raw (Machine.expected c)) :=
  ⟨gpu_sound compiled,Gpu.sound checked⟩

open FloatSource in
theorem circuit_application {reader writer src entry out : String} {contracts inputs : List String}
    {wasm image : List UInt8} {library : List Nat} {c : Candidate}
    (compiled : device64 reader writer src entry contracts = .ok (wasm,image))
    (checked : Circuit.Direct library ⟨[src],contracts,entry,inputs⟩ c out
      (wasm.map UInt8.toNat) (image.map UInt8.toNat ++ library)) :
    Ran reader "lower64" (KernelSource.Web.Machine.request src entry) (wasm.map UInt8.toNat) ∧
    read [src] contracts = .ok c.program ∧ arguments c.entry inputs = some c.args ∧
    Web.image c.program entry c.id = some (wasm.map UInt8.toNat) ∧
    applyMethod c.program.defs c.entry c.args = .ok c.value ∧
    Machine.runModule (wasm.map UInt8.toNat) entry c.args = some (Machine.expected c) ∧
    Machine.reported c.entry.decl.ret out = some (Machine.expected c) ∧
    (∀ l ∈ c.program.laws, l.decl.args.map Prod.snd = c.entry.decl.args.map Prod.snd ∧
      applyMethod c.program.defs l c.args = .ok 1) ∧
    ∃ p, Circuit.build entry (wasm.map UInt8.toNat) = some p ∧
      Circuit.wrapper entry p = image.map UInt8.toNat ∧
      Ran writer "compile" (wasm.map UInt8.toNat) (Circuit.wrapper entry p) ∧
      Circuit.run p c.args = some (Gpu.raw (Machine.expected c)) := by
  obtain ⟨front,back⟩ := device64_sound compiled
  obtain ⟨srcOK,args,web,value,vm,reported,laws,p,plan,file,result⟩ := Circuit.sound checked
  have same := List.append_cancel_right file
  exact ⟨front,srcOK,args,web,value,vm,reported,laws,p,plan,same,same.symm ▸ back,result⟩

open FloatSource in
theorem native_application {reader writer src entry out : String} {contracts inputs : List String}
    {wasm image : List UInt8} {c : Candidate}
    (compiled : emit64 "executable" reader writer src entry contracts = .ok (wasm,image))
    (checked : Native.Direct ⟨[src],contracts,entry,inputs⟩ c out
      (wasm.map UInt8.toNat) (image.map UInt8.toNat)) :
    (Ran reader "lower64" (KernelSource.Web.Machine.request src entry) (wasm.map UInt8.toNat) ∧
      Ran writer "executable" (wasm.map UInt8.toNat) (image.map UInt8.toNat)) ∧
    read [src] contracts = .ok c.program ∧ arguments c.entry inputs = some c.args ∧
    Web.image c.program entry c.id = some (wasm.map UInt8.toNat) ∧
    applyMethod c.program.defs c.entry c.args = .ok c.value ∧
    Machine.runModule (wasm.map UInt8.toNat) entry c.args = some (Machine.expected c) ∧
    Machine.reported c.entry.decl.ret out = some (Machine.expected c) ∧
    (∀ l ∈ c.program.laws, l.decl.args.map Prod.snd = c.entry.decl.args.map Prod.snd ∧
      applyMethod c.program.defs l c.args = .ok 1) ∧
    ∃ p, Circuit.build entry (wasm.map UInt8.toNat) = some p ∧
      Native.file p = some (image.map UInt8.toNat) ∧
      Circuit.run p c.args = some (Gpu.raw (Machine.expected c)) ∧
      X64.run (image.map UInt8.toNat) c.args = some (Gpu.raw (Machine.expected c)) :=
  ⟨emit64_sound compiled,Native.sound checked⟩

end Sator.OperaPipeline
