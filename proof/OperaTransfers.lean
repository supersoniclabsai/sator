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

/-- A transfer retains each complete U32 in order. In particular,
    changing an upper byte of a MIR slot cannot escape comparison. -/
theorem vector_snapshot {h : Store} {ptr : W} {words : Data}
    (ok : vectorWords h ptr = some words) :
    ∃ n, readWord h ptr = some n ∧ n.toNat = words.length ∧
      0 < words.length ∧ words.length < 1048576 ∧
      ptr.toNat / 4 + 1 + words.length ≤ h.size ∧
      ∀ i, i < words.length → ∃ v : W,
        h[ptr.toNat / 4 + 1 + i]? = some v ∧ words[i]? = some v.toNat := by
  unfold vectorWords at ok
  obtain ⟨n,header,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,bounds,eq⟩ := Option.bind_eq_some_iff.mp ok
  unfold guard at bounds
  split at bounds
  case isFalse => contradiction
  rename_i valid
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  cases Option.some.inj eq
  simp only [List.length_map,Array.length_toList,Array.size_extract]
  refine ⟨n,header,by omega,by omega,by omega,by omega,?_⟩
  intro i inside
  have index : ptr.toNat / 4 + 1 + i < h.size := by omega
  refine ⟨_,Array.getElem?_eq_getElem index,?_⟩
  rw [List.getElem?_map,Array.getElem?_toList,Array.getElem?_extract,
      ite_eq_left inside,Array.getElem?_eq_getElem index]
  rfl

theorem captured {events : Transfers} {id : Nat} {returning : Bool} {values : List W}
    {h : Store} {out : List Transfer} (ok : capture events id returning values h = some out) :
    ∃ seen ptr words, events = some seen ∧ seen.length < 4 ∧ values = [ptr] ∧
      (returning = true → ptr.toNat ≥ heapStart) ∧ vectorWords h ptr = some words ∧
      out = (id,returning,words) :: seen := by
  unfold capture at ok
  obtain ⟨seen,previous,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,bound,ok⟩ := Option.bind_eq_some_iff.mp ok
  unfold guard at bound
  split at bound
  case isFalse => contradiction
  rename_i limit
  match values with
  | [] | _::_::_ => contradiction
  | [ptr] =>
    cases returning with
    | false =>
      obtain ⟨words,snapshot,eq⟩ := Option.bind_eq_some_iff.mp ok
      exact ⟨seen,ptr,words,previous,limit,rfl,by simp,snapshot,(Option.some.inj eq).symm⟩
    | true =>
      obtain ⟨words,snapshot,eq⟩ := Option.bind_eq_some_iff.mp ok
      change outputWords h ptr = some words at snapshot
      unfold outputWords at snapshot
      obtain ⟨_,space,read⟩ := Option.bind_eq_some_iff.mp snapshot
      unfold guard at space
      split at space
      case isFalse => contradiction
      exact ⟨seen,ptr,words,previous,limit,rfl,fun _ => by assumption,read,(Option.some.inj eq).symm⟩

#print axioms vector_snapshot
#print axioms captured
end Sator.OperaPipeline.Trace
