import OperaTrace

/-! Expand the trace verdict into statements about the very same machine
    run which produced the output, including both scalar MIR snapshots. -/
namespace Sator.OperaPipeline.Trace
open KernelSource KernelSource.Web KernelSource.Web.Machine WasmBytes

theorem execution {methods : List Method} {id fuel : Nat}
    {input out : Data} {events : List Transfer}
    (ok : invokeWithTransfers methods id input fuel = some (out,some events)) :
    ∃ fs entry h₀ h ptr, methods.mapM prepare = some fs ∧ fs.toArray[id]? = some entry ∧
      vectorABI entry = true ∧ start input = some h₀ ∧
      runTraced fs.toArray id [0] h₀ fuel = some (([ptr],h),some events) ∧
      run fs.toArray id [0] h₀ fuel = some ([ptr],h) ∧ outputWords h ptr = some out := by
  unfold invokeWithTransfers at ok
  obtain ⟨fs,prepared,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨entry,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,abi,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨h₀,initial,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨⟨stack,h⟩,seen⟩,ran,ok⟩ := Option.bind_eq_some_iff.mp ok
  match stack with
  | [] | _::_::_ => contradiction
  | [ptr] =>
    obtain ⟨value,returned,equal⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj equal
    refine ⟨fs,entry,h₀,h,ptr,prepared,found,?_,initial,ran,by rw [run,ran]; rfl,returned⟩
    unfold guard at abi
    split at abi
    · assumption
    · contradiction

theorem scalar_boundary {compiler src entry : String} {seed wasm mir : Data}
    (ok : Observed compiler seed src ("scalar:" ++ entry) wasm (scalarPlan src entry mir wasm)) :
    ∃ ds methods id reader writer,
      KernelSource.read compiler = .ok ds ∧
      ds.findIdx? (·.name == "compile") = some id ∧
      ds.findIdx? (·.name == "lower_linked") = some reader ∧
      ds.findIdx? (·.name == "scalar_wasm") = some writer ∧
      Linked ds ds methods ∧ image methods "compile" id = seed ∧
      decodeImage methods seed = some methods ∧
      invokeWithTransfers methods id (request src ("scalar:" ++ entry)) budget =
        some (wasm,some [(reader,false,request src entry),(reader,true,mir),
          (writer,false,mir),(writer,true,wasm)]) := by
  obtain ⟨ds,methods,id,events,source,found,linked,canonical,decoded,_,resolved,run⟩ := ok
  unfold scalarPlan at resolved
  rw [resolve] at resolved
  obtain ⟨reader,front,rest⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨tail,next,equal⟩ := Option.bind_eq_some_iff.mp rest
  rw [resolve] at next
  obtain ⟨writer,back,last⟩ := Option.bind_eq_some_iff.mp next
  simp only [resolve,Option.bind_eq_bind,Option.bind_some] at last
  cases Option.some.inj last
  cases Option.some.inj equal
  exact ⟨ds,methods,id,reader,writer,source,found,front,back,linked,canonical,decoded,run⟩

theorem kernel_boundary {compiler src entry : String} {seed wasm input output : Data}
    {count : Nat}
    (built : inspect compiler seed src entry wasm [("kernel_wasm",request src entry,wasm)] = .ok ())
    (checked : Invocation.verify src entry wasm input output = .ok count) :
    Compilation.Generates compiler seed src entry wasm ∧
    Observed compiler seed src entry wasm [("kernel_wasm",request src entry,wasm)] ∧
    Invocation.Accepted src entry wasm input output count :=
  ⟨(sound built).1,(sound built).2,Invocation.sound checked⟩

#print axioms execution
#print axioms scalar_boundary
#print axioms kernel_boundary
end Sator.OperaPipeline.Trace
