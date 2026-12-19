import KernelLinear

/-! Compare ABI observations of both machines, including transfers that
    are absent because the call did not use the tracked vector ABI. -/
namespace Sator.KernelSource.Web.Machine.Linear

def project (out : Exit State) : Exit Store :=
  ((out.1.1,snapshot out.1.2),out.2)

def traced (book : Array Func) (entry : Nat) (args : List W) (h : Store) (fuel : Nat) :=
  (runWith handle book entry args (initial h) fuel).map project

theorem traced_eq {h : Store} (valid : Valid h) (book : Array Func) (entry : Nat)
    (args : List W) (fuel : Nat) :
    traced book entry args h fuel = runTraced book entry args h fuel := by
  have sim := run_eq book entry args fuel (initial_rel valid)
  unfold traced
  cases hd : runTraced book entry args h fuel with
  | none =>
    rw [hd] at sim
    rw [show runWith handle book entry args (initial h) fuel = none from sim]
    rfl
  | some out =>
    obtain ⟨⟨stack,h'⟩,t⟩ := out
    rw [hd] at sim
    obtain ⟨s,ran,rel⟩ := sim
    simp only [ran,Option.map_some,project,snapshot_eq rel]

def transfers (methods : List Method) (id : Nat) (input : List Nat)
    (fuel : Nat) : Option (List Nat × Transfers) := do
  let book := (← methods.mapM prepare).toArray
  let entry ← book[id]?
  guard (vectorABI entry)
  let (([ptr],h),events) ← traced book id [0] (← start input) fuel | none
  return (← outputWords h ptr,events)

theorem transfers_eq (methods : List Method) (id : Nat) (input : List Nat) (fuel : Nat) :
    transfers methods id input fuel = invokeWithTransfers methods id input fuel := by
  unfold transfers invokeWithTransfers
  cases st : start input with
  | none => simp
  | some h =>
    simp only [Option.bind_eq_bind,Option.bind_some,traced_eq (start_valid st).1]
    rfl

def emit (methods : List Method) (id : Nat) (input : List Nat) (fuel : Nat) :
    Option (List Nat) := do
  let data ← (transfers methods id input fuel).map Prod.fst
  guard (data.all (· < 256))
  return data

theorem emit_eq (methods : List Method) (id : Nat) (input : List Nat) (fuel : Nat) :
    emit methods id input fuel = invoke methods id input fuel := by
  rw [emit,transfers_eq]
  rfl

#print axioms transfers_eq
#print axioms emit_eq
end Sator.KernelSource.Web.Machine.Linear
