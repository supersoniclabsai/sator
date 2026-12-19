import Std

/-!
High-level representation of the pure scalar fragment. The input is a tree
with resolved method ids. Source variables still have lexical names.
-/

namespace Sator.Hir

inductive Ty where
  | word | bit
  deriving DecidableEq

inductive Value where
  | word (x : BitVec 32)
  | bit (x : Bool)

def Value.ty : Value → Ty
  | .word _ => .word
  | .bit _ => .bit

inductive Op where
  | add | sub | mul | and | or | xor | eq | ne | lt | le | gt | ge

def Op.check (op : Op) (a b : Ty) : Option Ty :=
  if a = b then
    match op with
    | .and | .or | .xor => some a
    | .eq | .ne => some .bit
    | .add | .sub | .mul => if a = .word then some .word else none
    | .lt | .le | .gt | .ge => if a = .word then some .bit else none
  else none

def Op.eval (op : Op) : Value → Value → Option Value
  | .word x, .word y =>
    some <| match op with
      | .add => .word (x + y)
      | .sub => .word (x - y)
      | .mul => .word (x * y)
      | .and => .word (x &&& y)
      | .or => .word (x ||| y)
      | .xor => .word (x ^^^ y)
      | .eq => .bit (x == y)
      | .ne => .bit (x != y)
      | .lt => .bit (decide (x < y))
      | .le => .bit (decide (x ≤ y))
      | .gt => .bit (decide (x > y))
      | .ge => .bit (decide (x ≥ y))
  | .bit x, .bit y =>
    match op with
    | .and => some (.bit (x && y))
    | .or => some (.bit (x || y))
    | .xor => some (.bit (x ^^ y))
    | .eq => some (.bit (x == y))
    | .ne => some (.bit (x != y))
    | _ => none
  | _, _ => none

theorem Op.sound {op : Op} {x y : Value} {t : Ty}
    (h : op.check x.ty y.ty = some t) :
    ∃ v, op.eval x y = some v ∧ v.ty = t := by
  cases x <;> cases y <;> cases op <;>
    simp [check, eval, Value.ty] at h ⊢ <;> exact h

structure Signature where
  args : List Ty
  result : Ty

abbrev API := Nat → Option Signature
abbrev Methods := Nat → List Value → Option Value

/-- Each resolved call uses a total implementation of the declared signature. -/
def Implements (api : API) (fs : Methods) : Prop :=
  ∀ i sig vs, api i = some sig → vs.map Value.ty = sig.args →
    ∃ v, fs i vs = some v ∧ v.ty = sig.result

inductive Prim where
  | literal (v : Value)
  | binary (op : Op)
  | select
  | call (method : Nat)

def Prim.check (api : API) : Prim → List Ty → Option Ty
  | .literal v, [] => some v.ty
  | .binary op, [a, b] => op.check a b
  | .select, [.bit, a, b] => if a = b then some a else none
  | .call i, ts =>
    match api i with
    | some sig => if ts = sig.args then some sig.result else none
    | none => none
  | _, _ => none

def Prim.eval (fs : Methods) : Prim → List Value → Option Value
  | .literal v, [] => some v
  | .binary op, [x, y] => op.eval x y
  | .select, [.bit c, x, y] => some (if c then x else y)
  | .call i, vs => fs i vs
  | _, _ => none

theorem Prim.sound {api : API} {fs : Methods} (ok : Implements api fs)
    {p : Prim} {vs : List Value} {t : Ty}
    (h : p.check api (vs.map Value.ty) = some t) :
    ∃ v, p.eval fs vs = some v ∧ v.ty = t := by
  cases p with
  | literal v =>
    cases vs with
    | nil => exact ⟨v, rfl, Option.some.inj h⟩
    | cons => simp [check] at h
  | binary op =>
    match vs with
    | [x, y] => exact Op.sound (op := op) (x := x) (y := y) h
    | [] | [_] | _ :: _ :: _ :: _ => simp [check] at h
  | select =>
    match vs with
    | [.bit c, x, y] =>
      change (if x.ty = y.ty then some x.ty else none) = some t at h
      split at h
      · rename_i e
        have xt := Option.some.inj h
        cases c
        · exact ⟨y, rfl, e.symm.trans xt⟩
        · exact ⟨x, rfl, xt⟩
      · contradiction
    | [.word _, _, _] | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
      simp [check, Value.ty] at h
  | call i =>
    cases e : api i with
    | none => simp [check, e] at h
    | some sig =>
      by_cases args : vs.map Value.ty = sig.args
      · simp [check, e, args] at h
        subst t
        exact ok i sig vs e args
      · simp [check, e, args] at h

/-! A lexical let and its continuation form a block. Each argument of a
primitive is evaluated in the scope of its parent. In particular the two
branches of a select do not see one another's locals. -/

mutual
  inductive Expr where
    | ref (name : String)
    | localDef (name : String) (init rest : Expr)
    | node (p : Prim) (args : Args)
  inductive Args where
    | nil
    | cons (head : Expr) (tail : Args)
end

abbrev Scope (α : Type) := String → Option α

def extend (ρ : Scope α) (name : String) (value : α) : Scope α :=
  fun k => if k = name then some value else ρ k

mutual
  def eval (fs : Methods) (ρ : Scope Value) : Expr → Option Value
    | .ref name => ρ name
    | .localDef name init rest => do
      let v ← eval fs ρ init
      eval fs (extend ρ name v) rest
    | .node p args => do
      let vs ← evalArgs fs ρ args
      p.eval fs vs
  def evalArgs (fs : Methods) (ρ : Scope Value) : Args → Option (List Value)
    | .nil => some []
    | .cons first rest => do
      let v ← eval fs ρ first
      let vs ← evalArgs fs ρ rest
      pure (v :: vs)
end

structure Inst where
  prim : Prim
  inputs : List Nat

abbrev Context := Scope (Nat × Ty)

structure Code where
  body : List Inst
  output : Nat
  ty : Ty

structure ArgCode where
  body : List Inst
  inputs : List Nat
  types : List Ty

mutual
  def lower (api : API) (ctx : Context) (base : Nat) : Expr → Option Code
    | .ref name => do
      let slot ← ctx name
      pure ⟨[], slot.1, slot.2⟩
    | .localDef name init rest =>
      if ctx name = none then do
        let x ← lower api ctx base init
        let y ← lower api (extend ctx name (x.output, x.ty)) (base + x.body.length) rest
        pure ⟨x.body ++ y.body, y.output, y.ty⟩
      else none
    | .node p args => do
      let a ← lowerArgs api ctx base args
      let t ← p.check api a.types
      pure ⟨a.body ++ [⟨p, a.inputs⟩], base + a.body.length, t⟩
  def lowerArgs (api : API) (ctx : Context) (base : Nat) : Args → Option ArgCode
    | .nil => some ⟨[], [], []⟩
    | .cons first rest => do
      let x ← lower api ctx base first
      let xs ← lowerArgs api ctx (base + x.body.length) rest
      pure ⟨x.body ++ xs.body, x.output :: xs.inputs, x.ty :: xs.types⟩
end

/-- The instruction interpreter has no lexical environment or type oracle. -/
def readSlots (slots : List Value) : List Nat → Option (List Value)
  | [] => some []
  | i :: is => do
    let v ← slots[i]?
    let vs ← readSlots slots is
    pure (v :: vs)

def run (fs : Methods) (slots : List Value) : List Inst → Option (List Value)
  | [] => some slots
  | i :: is => do
    let vs ← readSlots slots i.inputs
    let v ← i.prim.eval fs vs
    run fs (slots ++ [v]) is

theorem run_append (fs : Methods) (slots : List Value) (left right : List Inst) :
    run fs slots (left ++ right) = (run fs slots left).bind (fun s => run fs s right) := by
  induction left generalizing slots with
  | nil => rfl
  | cons i is ih => simp [run, ih, Option.bind_assoc]

theorem keep_slot {slots : List Value} {i : Nat} {v : Value} (h : slots[i]? = some v)
    (more : List Value) : (slots ++ more)[i]? = some v := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
  rwa [List.getElem?_append_left lt]

def Related (ctx : Context) (ρ : Scope Value) (slots : List Value) : Prop :=
  ∀ x i t, ctx x = some (i, t) → ∃ v, ρ x = some v ∧ slots[i]? = some v ∧ v.ty = t

theorem Related.keep {ctx : Context} {ρ : Scope Value} {slots : List Value}
    (h : Related ctx ρ slots) (more : List Value) : Related ctx ρ (slots ++ more) := by
  intro x i t hx
  obtain ⟨v, hv, get, ht⟩ := h x i t hx
  exact ⟨v, hv, keep_slot get more, ht⟩

theorem Related.bind {ctx : Context} {ρ : Scope Value} {slots : List Value}
    (h : Related ctx ρ slots) (name : String) {i : Nat} {v : Value} {t : Ty}
    (get : slots[i]? = some v) (ty : v.ty = t) :
    Related (extend ctx name (i,t)) (extend ρ name v) slots := by
  intro x j u hx
  by_cases same : x = name
  · subst x
    simp [extend] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨v, by simp [extend], get, ty⟩
  · simp [extend, same] at hx ⊢
    exact h x j u hx

/-! The recursive statements carry an arbitrary slot prefix. Evaluating an
operand can only append values, so previously compiled references are stable. -/

mutual
  theorem lower_sound {api : API} {fs : Methods} (ok : Implements api fs)
      (e : Expr) {ctx : Context} {ρ : Scope Value} {slots : List Value} {c : Code}
      (rel : Related ctx ρ slots) (h : lower api ctx slots.length e = some c) :
      ∃ v suffix, eval fs ρ e = some v ∧ v.ty = c.ty ∧
        run fs slots c.body = some (slots ++ suffix) ∧ suffix.length = c.body.length ∧
        (slots ++ suffix)[c.output]? = some v := by
    cases e with
    | ref name =>
      simp [lower, Option.bind_eq_some_iff] at h
      obtain ⟨i, t, hx, rfl⟩ := h
      obtain ⟨v, hv, get, ht⟩ := rel name i t hx
      exact ⟨v, [], hv, ht, by simp [run], rfl, by simpa using get⟩
    | localDef name init rest =>
      rw [lower] at h
      split at h
      · simp [Option.bind_eq_some_iff] at h
        obtain ⟨a, ha, b, hb, rfl⟩ := h
        obtain ⟨x, u, ex, tx, rx, len, get⟩ := lower_sound ok init rel ha
        have nested := (rel.keep u).bind name get tx
        rw [← len, ← List.length_append] at hb
        obtain ⟨y, w, ey, ty, ry, n, output⟩ := lower_sound ok rest nested hb
        refine ⟨y, u ++ w, ?_, ty, ?_, ?_, ?_⟩
        · simp [eval, ex, ey]
        · simp [run_append, rx, ry]
        · simp [len, n]
        · simpa using output
      · contradiction
    | node p args =>
      simp [lower, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, t, ht, rfl⟩ := h
      obtain ⟨vs, u, es, ts, rs, len, inputs⟩ := lowerArgs_sound ok args rel ha
      rw [← ts] at ht
      obtain ⟨v, ev, ty⟩ := Prim.sound ok ht
      refine ⟨v, u ++ [v], ?_, ty, ?_, ?_, ?_⟩
      · simp [eval, es, ev]
      · simp [run_append, rs, run, inputs, ev]
      · simp [len]
      · change (slots ++ (u ++ [v]))[slots.length + a.body.length]? = some v
        rw [← List.append_assoc, ← len, ← List.length_append]
        exact List.getElem?_concat_length
  termination_by structural e

  theorem lowerArgs_sound {api : API} {fs : Methods} (ok : Implements api fs)
      (args : Args) {ctx : Context} {ρ : Scope Value} {slots : List Value} {a : ArgCode}
      (rel : Related ctx ρ slots) (h : lowerArgs api ctx slots.length args = some a) :
      ∃ vs suffix, evalArgs fs ρ args = some vs ∧ vs.map Value.ty = a.types ∧
        run fs slots a.body = some (slots ++ suffix) ∧ suffix.length = a.body.length ∧
        readSlots (slots ++ suffix) a.inputs = some vs := by
    cases args with
    | nil =>
      simp [lowerArgs] at h
      subst a
      exact ⟨[], [], rfl, rfl, by simp [run], rfl, rfl⟩
    | cons first rest =>
      simp [lowerArgs, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, xs, hxs, rfl⟩ := h
      obtain ⟨v, u, ev, tv, rv, len, get⟩ := lower_sound ok first rel hx
      rw [← len, ← List.length_append] at hxs
      obtain ⟨vs, w, es, ts, rs, n, ins⟩ := lowerArgs_sound ok rest (rel.keep u) hxs
      refine ⟨v :: vs, u ++ w, ?_, ?_, ?_, ?_, ?_⟩
      · simp [evalArgs, ev, es]
      · simp [tv, ts]
      · simp [run_append, rv, rs]
      · simp [len, n]
      · rw [← List.append_assoc]
        simp only [readSlots, keep_slot get w, Option.bind_eq_bind, Option.bind_some,
          ins, Option.pure_def]
  termination_by structural args
end

#print axioms lower_sound

/-! A declarative typing judgment without instruction or slot indices. -/

def signature (ctx : Context) : Scope Ty :=
  fun name => (ctx name).map Prod.snd

theorem signature_extend (ctx : Context) (name : String) (slot : Nat) (t : Ty) :
    signature (extend ctx name (slot, t)) = extend (signature ctx) name t := by
  funext key
  by_cases e : key = name <;> simp [signature, extend, e]

mutual
  inductive Typed (api : API) : Scope Ty → Expr → Ty → Prop where
    | ref : γ name = some t → Typed api γ (.ref name) t
    | localDef : γ name = none → Typed api γ init t →
        Typed api (extend γ name t) rest u → Typed api γ (.localDef name init rest) u
    | node : TypedArgs api γ args ts → Prim.check api p ts = some t →
        Typed api γ (.node p args) t
  inductive TypedArgs (api : API) : Scope Ty → Args → List Ty → Prop where
    | nil : TypedArgs api γ .nil []
    | cons : Typed api γ x t → TypedArgs api γ xs ts →
        TypedArgs api γ (.cons x xs) (t :: ts)
end

mutual
  theorem lower_typed {api : API} (e : Expr) {ctx : Context} {base : Nat} {c : Code}
      (h : lower api ctx base e = some c) : Typed api (signature ctx) e c.ty := by
    cases e with
    | ref name =>
      simp [lower, Option.bind_eq_some_iff] at h
      obtain ⟨i, t, hx, rfl⟩ := h
      exact .ref (by simp [signature, hx])
    | localDef name init rest =>
      rw [lower] at h
      split at h
      · rename_i fresh
        simp [Option.bind_eq_some_iff] at h
        obtain ⟨a, ha, b, hb, rfl⟩ := h
        have hr := lower_typed rest hb
        rw [signature_extend] at hr
        exact .localDef (by simp [signature, fresh]) (lower_typed init ha) hr
      · contradiction
    | node p args =>
      simp [lower, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, t, ht, rfl⟩ := h
      exact .node (lowerArgs_typed args ha) ht
  termination_by structural e
  theorem lowerArgs_typed {api : API} (args : Args) {ctx : Context} {base : Nat} {a : ArgCode}
      (h : lowerArgs api ctx base args = some a) :
      TypedArgs api (signature ctx) args a.types := by
    cases args with
    | nil =>
      simp [lowerArgs] at h
      subst a
      exact .nil
    | cons first rest =>
      simp [lowerArgs, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, xs, hxs, rfl⟩ := h
      exact .cons (lower_typed first hx) (lowerArgs_typed rest hxs)
  termination_by structural args
end

/-- Each nonempty path strictly lowers a successful call ranking. -/
inductive Path (calls : Nat → List Nat) : Nat → Nat → Prop where
  | direct : j ∈ calls i → Path calls i j
  | via : j ∈ calls i → Path calls j k → Path calls i k

def Ranked (calls : Nat → List Nat) (rank : Nat → Nat) : Prop :=
  ∀ i j, j ∈ calls i → rank j < rank i

theorem path_decreases {calls : Nat → List Nat} {rank : Nat → Nat}
    (ok : Ranked calls rank) {i j : Nat} (p : Path calls i j) : rank j < rank i := by
  induction p with
  | direct e => exact ok _ _ e
  | via e _ ih => exact Nat.lt_trans ih (ok _ _ e)

theorem no_cycles {calls : Nat → List Nat} {rank : Nat → Nat}
    (ok : Ranked calls rank) (i : Nat) : ¬ Path calls i i :=
  fun p => (Nat.lt_irrefl _) (path_decreases ok p)

/-- Lift a proof for a method under hypotheses on its immediate callees
to the whole acyclic method table. -/
theorem by_callees {calls : Nat → List Nat} {rank : Nat → Nat}
    (ok : Ranked calls rank) (P : Nat → Prop)
    (step : ∀ i, (∀ j, j ∈ calls i → P j) → P i) (i : Nat) : P i := by
  suffices ∀ n k, rank k = n → P k from this _ i rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k e
    apply step
    intro j member
    exact ih (rank j) (e ▸ ok k j member) j rfl

/-! Reviewed obligations and candidate definitions remain independent inputs.
The following theorem grants no truth verdict. The proof checker must still
discharge each reviewed law against the exact implementation it has checked. -/

inductive Role where
  | method (result : Ty)
  | law
  deriving DecidableEq

structure Decl where
  name : String
  params : List (String × Ty)
  body : Expr
  role : Role

def Role.output : Role → Ty
  | .method t => t
  | .law => .bit

def lock (candidate reviewed : List Decl) : Option (List Decl × List Decl) :=
  if reviewed ≠ [] ∧ (∀ d ∈ candidate, d.role ≠ .law) ∧ (∀ d ∈ reviewed, d.role = .law) ∧
      ((candidate ++ reviewed).map Decl.name).Nodup then
    some (candidate, reviewed)
  else none

theorem lock_sound {candidate reviewed methods laws : List Decl}
    (h : lock candidate reviewed = some (methods, laws)) :
    methods = candidate ∧ laws = reviewed ∧ laws ≠ [] ∧
    (∀ d ∈ methods, d.role ≠ .law) ∧ (∀ d ∈ laws, d.role = .law) ∧
    ((methods ++ laws).map Decl.name).Nodup := by
  unfold lock at h
  split at h
  · rename_i ok
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, ok⟩
  · contradiction

def bodyCheck (api : API) (ctx : Context) (base : Nat) (d : Decl) : Option Code := do
  let c ← lower api ctx base d.body
  if c.ty = d.role.output then some c else none

theorem checked_law {api : API} {ctx : Context} {base : Nat} {d : Decl} {c : Code}
    (role : d.role = .law) (h : bodyCheck api ctx base d = some c) :
    c.ty = .bit ∧ Typed api (signature ctx) d.body .bit := by
  cases lowered : lower api ctx base d.body with
  | none => simp [bodyCheck, lowered] at h
  | some code =>
    simp [bodyCheck, lowered, role, Role.output] at h
    obtain ⟨typeEq, rfl⟩ := h
    have typed := lower_typed d.body lowered
    rw [typeEq] at typed
    exact ⟨typeEq, typed⟩

#print axioms lower_typed
#print axioms no_cycles
#print axioms by_callees
#print axioms lock_sound
#print axioms checked_law

end Sator.Hir
