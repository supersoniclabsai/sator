import Std

/-! Finite test results, package identity and owned files. File contents
    and observations are supplied by the external tools. -/
namespace Sator.Project

structure Example where
  call : Nat
  expected : String

abbrev Run := Nat → Option String

def passes (run : Run) (xs : List Example) : Bool :=
  !xs.isEmpty && xs.all (fun x => run x.call == some x.expected)

def success (run : Run) (selected : List (List Example)) : Bool :=
  !selected.isEmpty && selected.all (passes run)

theorem exact (run : Run) (selected : List (List Example)) :
    success run selected ↔ selected ≠ [] ∧
      ∀ test ∈ selected, test ≠ [] ∧ ∀ x ∈ test, run x.call = some x.expected := by
  simp [success, passes, List.all_eq_true]

theorem failure {run : Run} {selected : List (List Example)}
    {test : List Example} {x : Example} (ht : test ∈ selected) (hx : x ∈ test)
    (bad : run x.call ≠ some x.expected) : success run selected = false := by
  cases h : success run selected with
  | false => rfl
  | true => exact (bad (((exact run selected).mp h).2 test ht |>.2 x hx)).elim

structure Pin where
  name : String
  version : Nat × Nat × Nat
  digest : String
  deriving DecidableEq

abbrev Registry := String → Option Pin

abbrev agrees (r : Registry) (p : Pin) : Prop := r p.name = some p

def insert (r : Registry) (p : Pin) : Option Registry :=
  if r p.name = none ∨ agrees r p then
    some (fun n => if n = p.name then some p else r n)
  else none

theorem keeps {r next : Registry} {p : Pin} (h : insert r p = some next) :
    agrees next p ∧ ∀ q, agrees r q → agrees next q := by
  unfold insert at h
  split at h
  · rename_i cond
    cases h
    refine ⟨by simp [agrees], ?_⟩
    intro q hq
    unfold agrees at *
    by_cases eq : q.name = p.name
    · rw [eq] at hq
      rcases cond with fresh | same
      · simp [fresh] at hq
      · simpa [eq, same] using hq
    · simp [eq, hq]
  · contradiction

def resolve (r : Registry) : List Pin → Option Registry
  | [] => some r
  | p :: ps => (insert r p).bind (fun next => resolve next ps)

theorem all_pinned {r final : Registry} (ps : List Pin) (h : resolve r ps = some final) :
    ∀ p, agrees r p ∨ p ∈ ps → agrees final p := by
  induction ps generalizing r with
  | nil =>
    cases h
    simp
  | cons q qs ih =>
    cases step : insert r q with
    | none => simp [resolve, step] at h
    | some next =>
      simp [resolve, step] at h
      intro p hp
      apply ih h
      rcases hp with old | mem
      · exact .inl ((keeps step).2 p old)
      · rcases List.mem_cons.mp mem with rfl | tail
        · exact .inl (keeps step).1
        · exact .inr tail

theorem conflict {r : Registry} {ps : List Pin} {p q : Pin}
    (hp : p ∈ ps) (hq : q ∈ ps) (same : p.name = q.name) (diff : p ≠ q) :
    resolve r ps = none := by
  cases h : resolve r ps with
  | none => rfl
  | some final =>
    have a := all_pinned ps h p (.inr hp)
    have b := all_pinned ps h q (.inr hq)
    unfold agrees at a b
    rw [same, b] at a
    exact (diff (Option.some.inj a).symm).elim

inductive Slot where
  | absent
  | file (contents : List UInt8)
  | other
  deriving DecidableEq

def owned (s : Slot) (record : Option (List UInt8)) : Bool :=
  match s with
  | .file bytes => record == some bytes
  | _ => false

def install (s : Slot) (record staged : Option (List UInt8)) (replace : Bool) : Slot :=
  match staged with
  | none => s
  | some data => if s = .absent ∨ (replace ∧ owned s record) then .file data else s

theorem staging_failure (s : Slot) (record : Option (List UInt8)) (replace : Bool) :
    install s record none replace = s := rfl

theorem preserve {s : Slot} {record : Option (List UInt8)} (present : s ≠ .absent)
    (untracked : owned s record = false) (staged : Option (List UInt8)) (replace : Bool) :
    install s record staged replace = s := by
  cases staged <;> simp [install, present, untracked]

theorem removed_only_if_owned (s : Slot) (record : Option (List UInt8))
    (h : (if owned s record then Slot.absent else s) ≠ s) :
    ∃ bytes, s = .file bytes ∧ record = some bytes := by
  split at h
  · rename_i valid
    cases s <;> simp_all [owned]
  · contradiction

#print axioms exact
#print axioms failure
#print axioms keeps
#print axioms all_pinned
#print axioms conflict
#print axioms staging_failure
#print axioms preserve
#print axioms removed_only_if_owned
end Sator.Project
