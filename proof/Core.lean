import Std

/-!
The scalar contract at the HIR/MIR boundary.
An environment is partial on types. No missing binding has a type.
The value map is total, with arbitrary junk outside the checked domain.
-/
namespace Sator.Core

abbrev W := BitVec 32
inductive Ty where | word | bit
  deriving DecidableEq, Repr
inductive Op where
  | add | sub | mul | band | bor | bxor | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

def Well : Ty → W → Prop
  | .word, _ => True
  | .bit, v => v = 0 ∨ v = 1

def bit (b : Bool) : W := if b then 1 else 0
theorem bit_well (b : Bool) : Well .bit (bit b) := by cases b <;> simp [Well, bit]

def Op.result (op : Op) (t : Ty) : Option Ty :=
  match op with
  | .add | .sub | .mul => if t = .word then some .word else none
  | .band | .bor | .bxor => some t
  | .eq | .ne => some .bit
  | .lt | .le | .gt | .ge => if t = .word then some .bit else none

def Op.eval (op : Op) (x y : W) : W :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .band => x &&& y
  | .bor => x ||| y
  | .bxor => x ^^^ y
  | .eq => bit (x == y)
  | .ne => bit (x != y)
  | .lt => bit (decide (x < y))
  | .le => bit (decide (x ≤ y))
  | .gt => bit (decide (x > y))
  | .ge => bit (decide (x ≥ y))

theorem Op.preserves {x y : W} {t u : Ty} {op : Op}
    (ok : op.result t = some u) (hx : Well t x) (hy : Well t y) :
    Well u (op.eval x y) := by
  cases t <;> cases op <;> simp [result] at ok <;> subst u <;>
    first | exact True.intro | exact bit_well _ | skip
  all_goals
    simp only [Well] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [Well, eval]

inductive Inst where
  | word (v : W)
  | boolean (v : Bool)
  | binary (op : Op) (a b : Nat)
  | select (c a b : Nat)
  | call (f : Nat) (xs : List Nat)

abbrev Ctx := Nat → Option Ty
abbrev Env := Nat → W
abbrev Signatures := Nat → Option (List Ty × Ty)
abbrev Calls := Nat → List W → W

def Models (Γ : Ctx) (ρ : Env) : Prop := ∀ i t, Γ i = some t → Well t (ρ i)
inductive ArgTypes : List Ty → List W → Prop where
  | nil : ArgTypes [] []
  | cons : Well t w → ArgTypes ts ws → ArgTypes (t :: ts) (w :: ws)

def Realizes (S : Signatures) (F : Calls) : Prop :=
  ∀ f ts t vs, S f = some (ts, t) → ArgTypes ts vs → Well t (F f vs)

def argsOK (Γ : Ctx) (ts : List Ty) (xs : List Nat) : Bool :=
  ts.map some == xs.map Γ

theorem args_sound {Γ : Ctx} {ρ : Env} (m : Models Γ ρ) (ts : List Ty) (xs : List Nat)
    (h : argsOK Γ ts xs) : ArgTypes ts (xs.map ρ) := by
  induction ts generalizing xs with
  | nil => cases xs <;> simp [argsOK] at h <;> exact .nil
  | cons t ts ih =>
    cases xs with
    | nil => simp [argsOK] at h
    | cons i xs =>
      simp [argsOK] at h
      exact .cons (m i t h.1.symm) (ih xs (by simpa [argsOK] using h.2))

def infer (S : Signatures) (Γ : Ctx) : Inst → Option Ty
  | .word _ => some .word
  | .boolean _ => some .bit
  | .binary op a b => do
      let t ← Γ a
      if Γ b = some t then op.result t else none
  | .select c a b =>
      if Γ c = some .bit ∧ Γ a = Γ b then Γ a else none
  | .call f xs => do
      let (ts, t) ← S f
      if argsOK Γ ts xs then some t else none

def run (F : Calls) (ρ : Env) : Inst → W
  | .word v => v
  | .boolean v => bit v
  | .binary op a b => op.eval (ρ a) (ρ b)
  | .select c a b => if ρ c = 1 then ρ a else ρ b
  | .call f xs => F f (xs.map ρ)

theorem infer_sound {S : Signatures} {F : Calls} {Γ : Ctx} {ρ : Env}
    (sf : Realizes S F) (m : Models Γ ρ) (i : Inst) {t : Ty}
    (ok : infer S Γ i = some t) : Well t (run F ρ i) := by
  cases i with
  | word v => simp [infer] at ok; subst t; trivial
  | boolean b => simp [infer] at ok; subst t; exact bit_well b
  | binary op a b =>
    cases h : Γ a with
    | none => simp [infer, h] at ok
    | some u =>
      by_cases e : Γ b = some u
      · exact Op.preserves (by simpa [infer, h, e] using ok) (m a u h) (m b u e)
      · simp [infer, h, e] at ok
  | select c a b =>
    simp only [infer] at ok
    split at ok
    · rename_i h
      simp only [run]
      split
      · exact m a t ok
      · exact m b t (h.2.symm.trans ok)
    · contradiction
  | call f xs =>
    cases h : S f with
    | none => simp [infer, h] at ok
    | some p =>
      obtain ⟨ts, u⟩ := p
      by_cases e : argsOK Γ ts xs
      · simp [infer, h, e] at ok
        subst t
        exact sf f ts u _ h (args_sound m ts xs e)
      · simp [infer, h, e] at ok

def put {α : Type} (data : Nat → α) (atId : Nat) (v : α) : Nat → α :=
  fun i => if i = atId then v else data i

def check (S : Signatures) : List Inst → Nat → Ctx → Option Ctx
  | [], _, Γ => some Γ
  | i :: rest, n, Γ => do
    let t ← infer S Γ i
    check S rest (n+1) (put Γ n (some t))

def execute (F : Calls) : List Inst → Nat → Env → Env
  | [], _, ρ => ρ
  | i :: rest, n, ρ => execute F rest (n+1) (put ρ n (run F ρ i))

theorem check_sound {S : Signatures} {F : Calls} (sf : Realizes S F) (code : List Inst)
    {n : Nat} {Γ Δ : Ctx} {ρ : Env} (m : Models Γ ρ) (ok : check S code n Γ = some Δ) :
    Models Δ (execute F code n ρ) := by
  induction code generalizing n Γ ρ with
  | nil => simp [check] at ok; subst Δ; exact m
  | cons i rest ih =>
    cases h : infer S Γ i with
    | none => simp [check, h] at ok
    | some u =>
      apply ih (Γ := put Γ n (some u)) _ (by simpa [check, h] using ok)
      intro j t ht
      by_cases e : j = n
      · simp [put, e] at ht ⊢
        subst t
        exact infer_sound sf m i h
      · simp [put, e] at ht ⊢
        exact m j t ht

theorem valid_output {S : Signatures} {F : Calls} (sf : Realizes S F) (code : List Inst)
    {n : Nat} {Γ Δ : Ctx} {ρ : Env} (m : Models Γ ρ) (ok : check S code n Γ = some Δ)
    {i : Nat} {t : Ty} (hi : Δ i = some t) : Well t (execute F code n ρ i) :=
  check_sound sf code m ok i t hi

theorem no_call_cycle (rank : Nat → Nat) (edges : Nat → Nat → Prop)
    (decreases : ∀ a b, edges a b → rank b < rank a) :
    WellFounded (fun b a => edges a b) :=
  Subrelation.wf (fun {_ _} h => decreases _ _ h) (measure rank).wf

#print axioms valid_output
#print axioms no_call_cycle
end Sator.Core
