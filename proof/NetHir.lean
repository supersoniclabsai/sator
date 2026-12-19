import Dynamic

/-! Resolved source operations, recursive call typing and conditional lifting.
    Call depth here is a logical bound, independent of rewrite fuel. -/
namespace Sator.NetHir

open Sator.Core Sator.Dynamic

inductive Prim where
  | literal (t : Ty) (w : W)
  | binary (op : Op)
  | call (id : Nat)
  | bind (id : Nat)
  | apply
  | branch (yes no : Nat)

abbrev Methods := Nat → List Atom → Option Atom

/-- The scalar guard in the binding rule excludes the fallback cases. -/
def capture : Atom → Capture
  | .number t n => (t, n)
  | _ => (.word, 0)

def evaluate (fs : Methods) : Prim → List Atom → Option Atom
  | .literal t w, [] => some (.number t w)
  | .binary op, [.number t a, .number _ b] =>
      (op.result t).map fun u => .number u (op.eval a b)
  | .call id, args => fs id args
  | .bind id, args => some (.bound id (args.map capture))
  | .apply, [f, x] => do
      let (id, args) ← applyFn f x
      fs id args
  | .branch yes no, .number .bit guard :: args => fs (chosen guard yes no) args
  | _, _ => none

inductive Typed (book : Book) : Prim → List Kind → Kind → Prop where
  | literal : Well t w → Typed book (.literal t w) [] (.scalar t)
  | binary : op.result t = some u →
      Typed book (.binary op) [.scalar t, .scalar t] (.scalar u)
  | call : book i = some (ks, t) → ks.length ≤ 16 → Typed book (.call i) ks t
  | bind {ts : List Ty} : book i = some (ts.map Kind.scalar ++ [word], word) → ts.length ≤ 8 →
      Typed book (.bind i) (ts.map Kind.scalar) .closure
  | apply : Typed book .apply [.closure, word] word
  | branch : book y = some (ks, t) → book n = some (ks, t) → ks.length ≤ 15 →
      Typed book (.branch y n) (.scalar .bit :: ks) t

inductive Args (book : Book) : List Atom → List Kind → Prop where
  | nil : Args book [] []
  | cons : Has book x k → Args book xs ks → Args book (x :: xs) (k :: ks)

theorem Args.info {book : Book} {xs : List Atom} {ks : List Kind} (h : Args book xs ks) :
    xs.map Atom.kind = ks ∧ ∀ x ∈ xs, Valid book x := by
  induction h with
  | nil => simp
  | cons hx _ ih => simpa [hx.1, hx.2, ih.1] using ih.2

theorem Args.captures {book : Book} {xs : List Atom} {ts : List Ty}
    (h : Args book xs (ts.map Kind.scalar)) :
    (xs.map capture).map Prod.fst = ts ∧ ∀ p ∈ xs.map capture, Well p.1 p.2 := by
  induction ts generalizing xs with
  | nil =>
    cases h
    simp
  | cons t ts ih =>
    cases h with
    | cons hx tail =>
      obtain ⟨w, rfl, good⟩ := root_scalar hx
      obtain ⟨eq, valid⟩ := ih tail
      rw [List.map_cons, List.map_cons, eq]
      exact ⟨rfl, fun p hp => by
        rcases List.mem_cons.mp hp with rfl | m
        · exact good
        · exact valid p m⟩

def Returns (book : Book) (fs : Methods) : Prop :=
  ∀ i args t v, Ready book i args t → fs i args = some v → Has book v t

theorem typed_value {book : Book} {fs : Methods} {op : Prim} {ks : List Kind} {t : Kind}
    {xs : List Atom} {v : Atom} (calls : Returns book fs) (check : Typed book op ks t)
    (inputs : Args book xs ks) (ok : evaluate fs op xs = some v) : Has book v t := by
  cases check with
  | literal valid =>
    cases inputs
    cases ok
    exact ⟨rfl, valid⟩
  | binary result =>
    cases inputs with
    | cons left rest =>
      cases rest with
      | cons right empty =>
        cases empty
        obtain ⟨a, rfl, wa⟩ := root_scalar left
        obtain ⟨b, rfl, wb⟩ := root_scalar right
        simp [evaluate, result] at ok
        subst v
        exact binary_checked result wa wb
  | call sig limit =>
    exact calls _ _ _ _ (start_call sig limit inputs.info.1 inputs.info.2) ok
  | bind sig limit =>
    obtain ⟨eq, valid⟩ := inputs.captures
    cases ok
    apply bind_checked _ valid
    · rw [← eq] at sig
      simpa only [List.map_map, Function.comp_def] using sig
    · rw [← eq] at limit
      simpa using limit
  | apply =>
    cases inputs with
    | cons fn rest =>
      cases rest with
      | cons arg empty =>
        cases empty
        obtain ⟨i, args, eq, valid⟩ := apply_checked fn arg
        exact calls i args _ _ valid (by simpa [evaluate, eq] using ok)
  | branch left right limit =>
    cases inputs with
    | cons test rest =>
      obtain ⟨guard, rfl, flag⟩ := root_scalar test
      have selected := branch_checked flag left right limit rest.info.1 rest.info.2
      exact calls _ _ _ _ selected.1 ok

structure Step where
  op : Prim
  args : List Nat

structure Code where
  body : List Step
  result : Nat

abbrev Frame := Nat → Atom
abbrev Context := Nat → Option Kind
abbrev Program := Nat → Option Code

def frame (values : List Atom) : Frame := fun i => values[i]?.getD .tick
def context (types : List Kind) : Context := fun i => types[i]?

def executeBody (fs : Methods) : List Step → Nat → Frame → Nat → Option Atom
  | [], _, ρ, result => some (ρ result)
  | s :: rest, n, ρ, result => do
      let v ← evaluate fs s.op (s.args.map ρ)
      executeBody fs rest (n+1) (put ρ n v) result

inductive Checked (book : Book) : List Step → Nat → Context → Nat → Kind → Prop where
  | done : Γ i = some k → Checked book [] n Γ i k
  | step : ids.map Γ = ts.map some → Typed book op ts t →
      Checked book rest (n+1) (put Γ n (some t)) r k →
      Checked book (⟨op, ids⟩ :: rest) n Γ r k

def ModelsSlots (book : Book) (Γ : Context) (ρ : Frame) :=
  ∀ i k, Γ i = some k → Has book (ρ i) k

theorem slot_arguments {book : Book} {Γ : Context} {ρ : Frame}
    (slots : ModelsSlots book Γ ρ) (ids : List Nat) (ts : List Kind)
    (typed : ids.map Γ = ts.map some) : Args book (ids.map ρ) ts := by
  induction ids generalizing ts with
  | nil => cases ts <;> simp at typed <;> exact .nil
  | cons i ids ih =>
    cases ts with
    | nil => simp at typed
    | cons t ts =>
      simp at typed
      exact .cons (slots i t typed.1) (ih ts typed.2)

theorem checked_body {book : Book} {fs : Methods} {steps : List Step} {n r : Nat}
    {Γ : Context} {ρ : Frame} {t : Kind} {v : Atom}
    (calls : Returns book fs) (types : Checked book steps n Γ r t)
    (slots : ModelsSlots book Γ ρ) (ok : executeBody fs steps n ρ r = some v) :
    Has book v t := by
  induction types generalizing ρ with
  | done result =>
    cases ok
    exact slots _ _ result
  | @step op ts u rest n Γ r k ids inputs typed _ ih =>
    cases h : evaluate fs op (ids.map ρ) with
    | none => simp [executeBody, h] at ok
    | some value =>
      have valid := typed_value calls typed (slot_arguments slots _ _ inputs) h
      apply ih (ρ := put ρ n value) _ (by simpa [executeBody, h] using ok)
      intro i t accepted
      by_cases eq : i = n
      · subst i
        simp [put] at accepted
        subst t
        simpa [put] using valid
      · exact (by simpa [put, eq] using slots i t (by simpa [put, eq] using accepted))

def run (prog : Program) : Nat → Methods
  | 0 => fun _ _ => none
  | depth + 1 => fun i args => do
      let m ← prog i
      executeBody (run prog depth) m.body args.length (frame args) m.result

def WellFormed (prog : Program) (book : Book) :=
  ∀ i ts t, book i = some (ts,t) →
    ∃ m, prog i = some m ∧ Checked book m.body ts.length (context ts) m.result t

theorem recursive_returns {prog : Program} {book : Book} (good : WellFormed prog book)
    (depth : Nat) : Returns book (run prog depth) := by
  induction depth with
  | zero =>
    intro _ _ _ _ _ ok
    contradiction
  | succ d ih =>
    intro i args t v ready ok
    obtain ⟨m, body, check⟩ := good _ _ _ ready.1
    simp only [List.length_map] at check
    apply checked_body ih check _ (by simpa [run, body] using ok)
    intro j k member
    simp only [context, List.getElem?_map] at member
    cases h : args[j]? with
    | none => simp [h] at member
    | some x =>
      simp [h] at member
      subst k
      simpa [frame, h] using typed_parameter ready (List.mem_of_getElem? h)

/-! A lifted arm receives a compact ordered list of its external values.
    All local results move as a contiguous suffix. -/

abbrev Covered (base : Nat) (caps : List Nat) (i : Nat) := i < base → i ∈ caps

def Closed (base : Nat) (caps : List Nat) : List Step → Nat → Nat → Prop
  | [], n, r => r < n ∧ Covered base caps r
  | s :: rest, n, r =>
    (∀ i ∈ s.args, i < n ∧ Covered base caps i) ∧ Closed base caps rest (n+1) r

def slot (base : Nat) (caps : List Nat) (i : Nat) :=
  if i < base then caps.idxOf i else caps.length + (i - base)

def move (base : Nat) (caps : List Nat) (s : Step) : Step :=
  ⟨s.op, s.args.map (slot base caps)⟩

def lift (base : Nat) (caps : List Nat) (code : Code) : Code :=
  ⟨code.body.map (move base caps), slot base caps code.result⟩

def Agree (base : Nat) (caps : List Nat) (n : Nat) (ρ σ : Nat → α) : Prop :=
  ∀ i, i < n → Covered base caps i → σ (slot base caps i) = ρ i

theorem captured_values (base : Nat) (caps : List Nat) (ρ : Frame) :
    Agree base caps base ρ (frame (caps.map ρ)) := by
  intro i lt covered
  have idx := List.idxOf_lt_length_of_mem (covered lt)
  simp [frame, slot, lt, List.getElem?_eq_getElem idx]

theorem local_value {base n : Nat} {caps : List Nat} {ρ σ : Nat → α}
    (start : base ≤ n) (holds : Agree base caps n ρ σ) (v : α) :
    Agree base caps (n+1) (put ρ n v) (put σ (slot base caps n) v) := by
  intro i lt covered
  by_cases eq : i = n
  · subst i
    simp [put]
  have ne : slot base caps i ≠ slot base caps n := by
    by_cases ext : i < base
    · have idx := List.idxOf_lt_length_of_mem (covered ext)
      simp only [slot, ite_eq_left ext, ite_eq_right (Nat.not_lt.mpr start)]
      omega
    · simp only [slot, ite_eq_right ext, ite_eq_right (Nat.not_lt.mpr start)]
      omega
  simpa only [put, ite_eq_right ne, ite_eq_right eq] using holds i (by omega) covered

theorem next_slot {base n : Nat} {caps : List Nat} (start : base ≤ n) :
    slot base caps n + 1 = slot base caps (n+1) := by
  simp only [slot, ite_eq_right (Nat.not_lt.mpr start),
    ite_eq_right (show ¬ n+1 < base by omega)]
  omega

theorem move_types {book : Book} {steps : List Step} {n r base : Nat}
    {Γ Δ : Context} {t : Kind} {caps : List Nat}
    (types : Checked book steps n Γ r t)
    (start : base ≤ n) (safe : Closed base caps steps n r) (holds : Agree base caps n Γ Δ) :
    Checked book (steps.map (move base caps)) (slot base caps n) Δ (slot base caps r) t := by
  induction types generalizing Δ with
  | done result => exact .done ((holds _ safe.1 safe.2).trans result)
  | @step op ts u rest n Γ r k ids inputs typed _ ih =>
    apply Checked.step _ typed
    · rw [next_slot start]
      exact ih (by omega) safe.2 (local_value start holds (some u))
    · rw [List.map_map, ← inputs]
      exact List.map_congr_left (fun i h => holds i (safe.1 i h).1 (safe.1 i h).2)

theorem lifted_signature {book : Book} {base : Nat} {Γ : Context} {caps : List Nat}
    {params : List Kind} {code : Code} {ret : Kind}
    (types : Checked book code.body base Γ code.result ret)
    (safe : Closed base caps code.body base code.result)
    (supplied : caps.map Γ = params.map some) :
    Checked book (lift base caps code).body params.length (context params)
      (lift base caps code).result ret := by
  have holds : Agree base caps base Γ (context params) := by
    intro i lt covered
    have idx := List.idxOf_lt_length_of_mem (covered lt)
    have atArg := congrArg (fun xs => xs[caps.idxOf i]?) supplied
    simp [List.getElem?_map, List.getElem?_eq_getElem idx] at atArg
    cases h : params[caps.idxOf i]? with
    | none => simp [h] at atArg
    | some k => simpa [context, slot, lt, h] using atArg.symm
  have lengths := congrArg List.length supplied
  simp at lengths
  simpa [lift, slot, lengths] using move_types types (Nat.le_refl _) safe holds

theorem move_body (fs : Methods) (steps : List Step) (base n r : Nat)
    (caps : List Nat) (ρ σ : Frame) (start : base ≤ n) (safe : Closed base caps steps n r)
    (holds : Agree base caps n ρ σ) :
    executeBody fs (steps.map (move base caps)) (slot base caps n) σ (slot base caps r) =
    executeBody fs steps n ρ r := by
  induction steps generalizing n ρ σ with
  | nil => exact congrArg some (holds r safe.1 safe.2)
  | cons s rest ih =>
    have inputs : (s.args.map (slot base caps)).map σ = s.args.map ρ := by
      rw [List.map_map]
      exact List.map_congr_left (fun i h => holds i (safe.1 i h).1 (safe.1 i h).2)
    simp only [List.map_cons, move, executeBody, inputs, next_slot start]
    cases h : evaluate fs s.op (s.args.map ρ) with
    | none => rfl
    | some v => exact ih (n+1) _ _ (by omega) safe.2 (local_value start holds v)

theorem lifted_arm (fs : Methods) (base : Nat) (code : Code) (caps : List Nat) (ρ : Frame)
    (safe : Closed base caps code.body base code.result) :
    executeBody fs (lift base caps code).body (caps.map ρ).length (frame (caps.map ρ))
      (lift base caps code).result = executeBody fs code.body base ρ code.result := by
  have eq := move_body fs code.body base base code.result caps ρ _ (Nat.le_refl _) safe
    (captured_values base caps ρ)
  simpa [lift, slot] using eq

theorem guarded_call (prog : Program) (depth base yes no : Nat)
    (left right : Code) (caps : List Nat) (ρ : Frame) (guard : W)
    (ybody : prog yes = some (lift base caps left))
    (nbody : prog no = some (lift base caps right))
    (ysafe : Closed base caps left.body base left.result)
    (nsafe : Closed base caps right.body base right.result) :
    evaluate (run prog (depth+1)) (.branch yes no) (.number .bit guard :: caps.map ρ) =
    if guard = 1 then executeBody (run prog depth) left.body base ρ left.result
    else executeBody (run prog depth) right.body base ρ right.result := by
  rw [evaluate, chosen]
  split
  · simp only [run, ybody]
    exact lifted_arm (run prog depth) base left caps ρ ysafe
  · simp only [run, nbody]
    exact lifted_arm (run prog depth) base right caps ρ nsafe

#print axioms typed_value
#print axioms checked_body
#print axioms recursive_returns
#print axioms captured_values
#print axioms local_value
#print axioms lifted_signature
#print axioms lifted_arm
#print axioms guarded_call

end Sator.NetHir
