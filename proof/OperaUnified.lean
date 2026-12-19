import OperaApplication
import OperaTrace

/-! Composition at the single-module compiler boundary. The unified
    execution has no externally supplied MIR. Require agreement with
    the separate pipeline and its contract verdict on the same bytes. -/
namespace Sator.OperaPipeline
open Core Laws KernelSource.Web.Machine.Compilation

theorem unified_scalar {compiler reader writer src entry : String} {contracts : List String}
    {seed : WasmBytes.Data} {bytes : List UInt8} {book : VerifySource.Book} {root : VerifySource.Method}
    (unified : certify compiler seed src ("scalar:" ++ entry) (bytes.map UInt8.toNat) = .ok ())
    (compiled : build reader (some writer) src entry contracts = .ok bytes)
    (checked : Verdict.Direct ⟨[src],contracts,entry⟩ book root (bytes.map UInt8.toNat)) :
    Generates compiler seed src ("scalar:" ++ entry) (bytes.map UInt8.toNat) ∧
    (∃ mir, Ran reader "lower_linked" (KernelSource.Web.Machine.request src entry) mir ∧
      wire root = some mir ∧ Ran writer "compile" mir (bytes.map UInt8.toNat)) ∧
    (∀ m ∈ book.laws, Holds (Models (CAbi.context m.types)) m.body) ∧
    ∀ ρ, Models (CAbi.context root.types) ρ →
      WasmBytes.runModule (Verdict.bytes root.name) root.types root.body.code.length
        (WasmBytes.instructions root.body.code root.types.length root.body.output).length
        ρ (bytes.map UInt8.toNat) = some (result root.body ρ) ∧
      Well root.out (result root.body ρ) :=
  ⟨sound unified,scalar_application compiled checked⟩

open FloatSource in
theorem unified_binary64 {compiler reader src entry out : String} {contracts inputs : List String}
    {seed : WasmBytes.Data} {bytes : List UInt8} {c : Candidate}
    (unified : certify compiler seed src ("binary64:" ++ entry) (bytes.map UInt8.toNat) = .ok ())
    (compiled : build reader none src entry contracts = .ok bytes)
    (checked : Web.Direct ⟨[src],contracts,entry,inputs⟩ c out (bytes.map UInt8.toNat))
    (vm : Machine.agrees c (bytes.map UInt8.toNat)) :
    Generates compiler seed src ("binary64:" ++ entry) (bytes.map UInt8.toNat) ∧
    Ran reader "lower64" (KernelSource.Web.Machine.request src entry) (bytes.map UInt8.toNat) ∧
    read [src] contracts = .ok c.program ∧ arguments c.entry inputs = some c.args ∧
    Web.image c.program entry c.id = some (bytes.map UInt8.toNat) ∧
    applyMethod c.program.defs c.entry c.args = .ok c.value ∧
    Machine.runModule (bytes.map UInt8.toNat) entry c.args = some (Machine.expected c) ∧
    Machine.reported c.entry.decl.ret out = some (Machine.expected c) ∧
    ∀ l ∈ c.program.laws, l.decl.args.map Prod.snd = c.entry.decl.args.map Prod.snd ∧
      applyMethod c.program.defs l c.args = .ok 1 :=
  ⟨sound unified,binary64_application compiled checked vm⟩

theorem traced_scalar {compiler reader writer src entry : String} {contracts : List String}
    {seed : WasmBytes.Data} {bytes : List UInt8} {book : VerifySource.Book} {root : VerifySource.Method}
    (unified : Trace.scalar compiler seed src entry contracts (bytes.map UInt8.toNat) = .ok ())
    (compiled : build reader (some writer) src entry contracts = .ok bytes)
    (checked : Verdict.Direct ⟨[src],contracts,entry⟩ book root (bytes.map UInt8.toNat)) :
    Generates compiler seed src ("scalar:" ++ entry) (bytes.map UInt8.toNat) ∧
    (∃ mir, Ran reader "lower_linked" (KernelSource.Web.Machine.request src entry) mir ∧
      wire root = some mir ∧ Ran writer "compile" mir (bytes.map UInt8.toNat) ∧
      Trace.Observed compiler seed src ("scalar:" ++ entry) (bytes.map UInt8.toNat)
        (Trace.scalarPlan src entry mir (bytes.map UInt8.toNat))) ∧
    (∀ m ∈ book.laws, Holds (Models (CAbi.context m.types)) m.body) ∧
    ∀ ρ, Models (CAbi.context root.types) ρ →
      WasmBytes.runModule (Verdict.bytes root.name) root.types root.body.code.length
        (WasmBytes.instructions root.body.code root.types.length root.body.output).length
        ρ (bytes.map UInt8.toNat) = some (result root.body ρ) ∧
      Well root.out (result root.body ρ) :=
  by
    obtain ⟨generated,other,m,observed,source,found,wireEq,trace⟩ := Trace.scalar_sound unified
    obtain ⟨origin,selected,_⟩ := Verdict.direct_sound checked
    have eq : other = book := Except.ok.inj (source.symm.trans origin)
    subst other
    have chosen : m = root := Option.some.inj (found.symm.trans selected)
    subst m
    obtain ⟨⟨mir,lowered,eqMir,written⟩,laws⟩ := scalar_application compiled checked
    have same : observed = mir := Option.some.inj (wireEq.symm.trans eqMir)
    subst observed
    exact ⟨generated,⟨mir,lowered,eqMir,written,trace⟩,laws⟩

open FloatSource in
theorem traced_binary64 {compiler reader src entry out : String} {contracts inputs : List String}
    {seed : WasmBytes.Data} {bytes : List UInt8} {c : Candidate}
    (unified : Trace.inspect compiler seed src ("binary64:" ++ entry) (bytes.map UInt8.toNat)
      [("lower64",KernelSource.Web.Machine.request src entry,bytes.map UInt8.toNat)] = .ok ())
    (compiled : build reader none src entry contracts = .ok bytes)
    (checked : Web.Direct ⟨[src],contracts,entry,inputs⟩ c out (bytes.map UInt8.toNat))
    (vm : Machine.agrees c (bytes.map UInt8.toNat)) :
    Generates compiler seed src ("binary64:" ++ entry) (bytes.map UInt8.toNat) ∧
    Trace.Observed compiler seed src ("binary64:" ++ entry) (bytes.map UInt8.toNat)
      [("lower64",KernelSource.Web.Machine.request src entry,bytes.map UInt8.toNat)] ∧
    Ran reader "lower64" (KernelSource.Web.Machine.request src entry) (bytes.map UInt8.toNat) ∧
    read [src] contracts = .ok c.program ∧ arguments c.entry inputs = some c.args ∧
    Web.image c.program entry c.id = some (bytes.map UInt8.toNat) ∧
    applyMethod c.program.defs c.entry c.args = .ok c.value ∧
    Machine.runModule (bytes.map UInt8.toNat) entry c.args = some (Machine.expected c) ∧
    Machine.reported c.entry.decl.ret out = some (Machine.expected c) ∧
    ∀ l ∈ c.program.laws, l.decl.args.map Prod.snd = c.entry.decl.args.map Prod.snd ∧
      applyMethod c.program.defs l c.args = .ok 1 :=
  ⟨(Trace.sound unified).1,(Trace.sound unified).2,binary64_application compiled checked vm⟩

#print axioms traced_scalar
#print axioms traced_binary64
#print axioms unified_scalar
#print axioms unified_binary64
end Sator.OperaPipeline
