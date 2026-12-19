import KernelLinearABI

/-! The public replay rejects direct accesses into unallocated memory.
    For accepted executions we can drop this extra restriction and use
    just the bounds of the fixed 512-page memory for aligned words. -/
namespace Sator.KernelSource.Web.Machine.Linear

def fits (p : W) : Bool := p.toNat % 4 == 0 && p.toNat + 4 ≤ heapEnd

/-- Direct memory operations do not inspect the allocator global.
    The allocator and snapshot projection still use the actual cursor. -/
def full : Handler State
  | .load p,r,s,t => do
    guard (fits p)
    return (r.push (← s.mem p),s,t)
  | .store p v,r,s,t => do
    guard (fits p)
    return (r,⟨s.top,Heap.write s.mem p v⟩,t)
  | .address p i,r,s,t => do
    guard (fits p)
    return (r.push (← Address.run checkedAddress s.mem p i),s,t)
  | op,r,s,t => handle op r s t

theorem fits_of_access {h : Store} {s : State} {p : W} (rel : Rel h s)
    (inside : accessible s p) : fits p := by
  rw [access_eq rel] at inside
  have hi := rel.valid.2
  simp only [fits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at *
  exact ⟨inside.1,by omega⟩

theorem full_step {h : Store} {s : State} {op : Effect} {r : Registers}
    {t : Transfers} {out : StepResult State} (rel : Rel h s)
    (ok : handle op r s t = some out) : full op r s t = some out := by
  cases op with
  | plain | alloc | observe => exact ok
  | load p | store p _ | address p _ =>
    by_cases a : accessible s p
    · simpa [full,handle,guard,a,fits_of_access rel a] using ok
    · simp [handle,a] at ok

theorem full_drive (book : Array Func) (fuel : Nat) (r : Registers) (t : Transfers)
    {h : Store} {s : State} {out : Exit State} (rel : Rel h s)
    (ok : drive handle book fuel r s t = some out) :
    drive full book fuel r s t = some out := by
  induction fuel generalizing r t h s with
  | zero => contradiction
  | succ fuel ih =>
    rw [drive] at ok ⊢
    cases ctrl : dispatch book r with
    | none => rw [ctrl] at ok; contradiction
    | some tr =>
      rw [ctrl] at ok
      cases tr with
      | done => exact ok
      | more op next =>
        simp only at ok ⊢
        have sim := step rel op next t
        cases hd : dense op next h t with
        | none =>
          rw [hd] at sim
          rw [show handle op next s t = none from sim] at ok
          contradiction
        | some result =>
          obtain ⟨next',h',t'⟩ := result
          rw [hd] at sim
          obtain ⟨s',hl,same⟩ := sim
          rw [hl] at ok
          rw [full_step rel hl]
          exact ih next' t' same ok

/-- No converse for failures. The dense interpreter need not accept a
    program that reads zero from the first free word. -/
theorem full_run {book : Array Func} {entry fuel : Nat} {args stack : List W}
    {h h' : Store} {s : State} {t : Transfers} (rel : Rel h s)
    (ok : runTraced book entry args h fuel = some ((stack,h'),t)) :
    ∃ final, runWith full book entry args s fuel = some ((stack,final),t) ∧
      Rel h' final ∧ snapshot final = h' := by
  have sim := run_eq book entry args fuel rel
  rw [ok] at sim
  obtain ⟨final,ran,same⟩ := sim
  refine ⟨final,?_,same,snapshot_eq same⟩
  unfold runWith at ran ⊢
  obtain ⟨f,found,rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨ls,entered,exec⟩ := Option.bind_eq_some_iff.mp rest
  exact Option.bind_eq_some_iff.mpr ⟨f,found,Option.bind_eq_some_iff.mpr
    ⟨ls,entered,full_drive book fuel _ _ rel exec⟩⟩

#print axioms full_run

/-- The vector ABI reads the same bytes and events after a run bounded
    by the full address space. Expose the initial and final memories so
    this applies both to the compiler fixed point and to its MIR trace. -/
theorem full_transfer {methods : List Method} {id fuel : Nat} {input output : List Nat}
    {events : Transfers}
    (ok : invokeWithTransfers methods id input fuel = some (output,events)) :
    ∃ fs entry h ptr final,
      methods.mapM prepare = some fs ∧ fs.toArray[id]? = some entry ∧ vectorABI entry ∧
      start input = some h ∧
      runWith full fs.toArray id [0] (initial h) fuel = some (([ptr],final),events) ∧
      outputWords (snapshot final) ptr = some output := by
  unfold invokeWithTransfers at ok
  obtain ⟨fs,prepared,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨entry,found,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,abi,rest⟩ := Option.bind_eq_some_iff.mp rest
  have valid : vectorABI entry := by
    unfold guard at abi
    split at abi
    · assumption
    · contradiction
  obtain ⟨h,started,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨⟨stack,h'⟩,t⟩,ran,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases stack with
  | nil => contradiction
  | cons ptr stack =>
    cases stack with
    | cons => contradiction
    | nil =>
      obtain ⟨out,words,eq⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨final,exec,_,snap⟩ := full_run (initial_rel (start_valid started).1) ran
      cases Option.some.inj eq
      exact ⟨fs,entry,h,ptr,final,prepared,found,valid,started,exec,snap.symm ▸ words⟩

#print axioms full_transfer
end Sator.KernelSource.Web.Machine.Linear
