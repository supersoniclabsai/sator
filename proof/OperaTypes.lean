import OperaWasm

/-! The writer checks operand and result types with a table of numeric
    tags. Future or missing slots are represented by 2. We model records
    after structural checks, with the tags of the linked scalar IR. -/
namespace Sator.OperaWasm
open Core WasmBytes

def kind : Option Ty → Nat
  | some .word => 0
  | some .bit => 1
  | none => 2

abbrev Kinds := Nat → Nat

def table (Γ : Ctx) : Kinds := fun i => kind (Γ i)

def inferBinary (t left right : Nat) : Nat :=
  if t < 3 ∨ t > 14 ∨ left ≠ right ∨ left > 1 then 2
  else if t ≤ 5 then (if left = 0 then 0 else 2)
  else if t ≤ 8 then left
  else if t ≤ 10 ∨ left = 0 then 1 else 2

theorem binary_types (op : Op) (a b : Option Ty) :
    inferBinary (tag op) (kind a) (kind b) =
    kind (a.bind fun t => if b = some t then op.result t else none) := by
  cases a with
  | none => simp [inferBinary,kind]
  | some x =>
    cases b with
    | none => cases x <;> cases op <;> rfl
    | some y => cases x <;> cases y <;> cases op <;> rfl

def inferKind (ks : Kinds) : Inst → Nat
  | .word _ => 0
  | .boolean _ => 1
  | .binary op a b => inferBinary (tag op) (ks a) (ks b)
  | .select c a b => if ks c ≠ 1 ∨ ks a ≠ ks b then 2 else ks a
  | .call .. => 2

private theorem select_type (x y z : Option Ty) :
    (if kind x ≠ 1 ∨ kind y ≠ kind z then 2 else kind y) =
    kind (if x = some .bit ∧ y = z then y else none) := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;>
    rcases z with _ | (_ | _) <;> rfl

theorem instruction_type (Γ : Ctx) (i : Inst) :
    inferKind (table Γ) i = kind (infer noImports Γ i) := by
  cases i with
  | word | boolean | call => rfl
  | binary op a b => exact binary_types op (Γ a) (Γ b)
  | select c a b => exact select_type (Γ c) (Γ a) (Γ b)

def typePass : List Inst → Nat → Kinds → Option Kinds
  | [], _, ks => some ks
  | i::rest, n, ks =>
    let t := inferKind ks i
    if t > 1 then none else typePass rest (n+1) (put ks n t)

theorem update (Γ : Ctx) (n : Nat) (t : Ty) :
    put (table Γ) n (kind (some t)) = table (put Γ n (some t)) := by
  funext i
  by_cases h : i = n <;> simp [table,put,h]

theorem same_check (code : List Inst) (n : Nat) (Γ : Ctx) :
    typePass code n (table Γ) = (check noImports code n Γ).map table := by
  induction code generalizing n Γ with
  | nil => rfl
  | cons i rest ih =>
    rw [typePass,instruction_type,check]
    cases h : infer noImports Γ i with
    | none => rfl
    | some t =>
      have ok : ¬kind (some t) > 1 := by cases t <;> decide
      simp only [ite_eq_right ok,update,ih,Option.bind_eq_bind,Option.bind_some]

theorem writer_sound (label : Data) (types : List Ty) (code : List Inst) (r : Nat)
    (out : Ty) (ks : Kinds) (name : label.length ≤ 255) (params : types.length ≤ 1000)
    (slots : types.length + code.length ≤ 50000)
    (pass : typePass code types.length (table (context types)) = some ks)
    (result : ks r = kind (some out)) :
    ∃ file, assemble label types code r = some file ∧ file = moduleBytes label types code r ∧
      ∀ ρ, Models (context types) ρ →
        runModule label types code.length (instructions code types.length r).length ρ file =
          some (execute noCalls code types.length ρ r) ∧
        Well out (execute noCalls code types.length ρ r) := by
  rw [same_check] at pass
  cases ok : check noImports code types.length (context types) with
  | none => simp [ok] at pass
  | some Δ =>
    simp only [ok,Option.map_some,Option.some.injEq] at pass
    subst ks
    have ty : Δ r = some out := by
      unfold table at result
      cases h : Δ r with
      | none => cases out <;> simp [h,kind] at result
      | some t => cases t <;> cases out <;> simp [h,kind] at result ⊢
    obtain ⟨file,built,exactBytes,exec⟩ := stage_correct label types code r name params slots ok ty
    refine ⟨file,built,exactBytes,?_⟩
    intro ρ valid
    rw [exec,ite_eq_left ((input_model _ _).mpr valid)]
    exact ⟨rfl,check_sound closed code valid ok r out ty⟩

end Sator.OperaWasm

#print axioms Sator.OperaWasm.same_check
#print axioms Sator.OperaWasm.writer_sound
