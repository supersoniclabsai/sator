import Core
import Hir

/-! Translate named-source lowering results to the numbered scalar contract. -/

namespace Sator.Hir

def Ty.core : Ty → Core.Ty
  | .word => .word
  | .bit => .bit

def Value.bits : Value → Core.W
  | .word x => x
  | .bit b => Core.bit b

def Op.core : Op → Core.Op
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .and => .band
  | .or => .bor
  | .xor => .bxor
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le
  | .gt => .gt
  | .ge => .ge

def Inst.core (i : Inst) : Option Core.Inst :=
  match i.prim, i.inputs with
  | .literal (.word x), [] => some (.word x)
  | .literal (.bit b), [] => some (.boolean b)
  | .binary op, [a, b] => some (.binary op.core a b)
  | .select, [c, a, b] => some (.select c a b)
  | .call f, xs => some (.call f xs)
  | _, _ => none

def signatures (api : API) : Core.Signatures :=
  fun f => (api f).map (fun s => (s.args.map Ty.core, s.result.core))

def Inputs (Γ : Core.Ctx) (ids : List Nat) (ts : List Ty) : Prop :=
  ids.map Γ = ts.map (fun t => some t.core)

theorem op_checked (op : Op) (a b t : Ty) (ok : op.check a b = some t) :
    a = b ∧ op.core.result a.core = some t.core := by
  cases op <;> cases a <;> cases b <;> simp [Op.check] at ok <;> subst t <;> exact ⟨rfl, rfl⟩

theorem primitive_checked {api : API} {Γ : Core.Ctx} {p : Prim} {ts : List Ty}
    {t : Ty} {ids : List Nat} (inputs : Inputs Γ ids ts)
    (ok : p.check api ts = some t) :
    ∃ i, (Inst.mk p ids).core = some i ∧ Core.infer (signatures api) Γ i = some t.core := by
  cases p with
  | literal v =>
    cases ts with
    | nil =>
      simp [Prim.check] at ok
      subst t
      simp [Inputs] at inputs
      subst ids
      cases v <;> exact ⟨_, rfl, rfl⟩
    | cons => simp [Prim.check] at ok
  | binary op =>
    match ts with
    | [a, b] =>
      obtain ⟨rfl, result⟩ := op_checked op a b t ok
      match ids with
      | [i, j] =>
        simp [Inputs] at inputs
        exact ⟨.binary op.core i j, rfl, by simp [Core.infer, inputs.1, inputs.2, result]⟩
      | [] | [_] | _ :: _ :: _ :: _ => simp [Inputs] at inputs
    | [] | [_] | _ :: _ :: _ :: _ => simp [Prim.check] at ok
  | select =>
    match ts with
    | [.bit, a, b] =>
      simp [Prim.check] at ok
      obtain ⟨rfl, rfl⟩ := ok
      match ids with
      | [c, i, j] =>
        simp [Inputs] at inputs
        exact ⟨.select c i j, rfl, by
          simp [Core.infer, inputs.1, inputs.2.1, inputs.2.2, Ty.core]⟩
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [Inputs] at inputs
    | [.word, _, _] | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [Prim.check] at ok
  | call f =>
    cases h : api f with
    | none => simp [Prim.check, h] at ok
    | some sig =>
      simp [Prim.check, h] at ok
      obtain ⟨rfl, rfl⟩ := ok
      refine ⟨.call f ids, rfl, ?_⟩
      simp [Core.infer, signatures, h, Core.argsOK]
      exact inputs.symm

theorem check_append (api : API) (xs ys : List Core.Inst) (n : Nat) (Γ : Core.Ctx) :
    Core.check (signatures api) (xs ++ ys) n Γ =
      (Core.check (signatures api) xs n Γ).bind
        (fun Δ => Core.check (signatures api) ys (n + xs.length) Δ) := by
  induction xs generalizing n Γ with
  | nil => rfl
  | cons i is ih =>
    simp [Core.check, ih, Option.bind_assoc, Nat.add_assoc, Nat.add_comm 1]

theorem check_earlier (api : API) {xs : List Core.Inst} {n i : Nat} {Γ Δ : Core.Ctx}
    (ok : Core.check (signatures api) xs n Γ = some Δ) (hi : i < n) : Δ i = Γ i := by
  induction xs generalizing n Γ with
  | nil => simp [Core.check] at ok; subst Δ; rfl
  | cons x xs ih =>
    simp [Core.check, Option.bind_eq_some_iff] at ok
    obtain ⟨t, _, h⟩ := ok
    exact (ih h (Nat.lt_succ_of_lt hi)).trans (by simp [Core.put, Nat.ne_of_lt hi])

def Checked (api : API) (body : List Inst) (n : Nat) (Γ Δ : Core.Ctx) : Prop :=
  ∃ code, body.mapM Inst.core = some code ∧ code.length = body.length ∧
    Core.check (signatures api) code n Γ = some Δ

theorem Checked.append {api : API} {xs ys : List Inst} {n : Nat} {Γ Δ Θ : Core.Ctx}
    (a : Checked api xs n Γ Δ) (b : Checked api ys (n + xs.length) Δ Θ) :
    Checked api (xs ++ ys) n Γ Θ := by
  obtain ⟨x, ex, len, cx⟩ := a
  obtain ⟨y, ey, n', cy⟩ := b
  exact ⟨x ++ y, by simp [ex, ey], by simp [len, n'], by simp [check_append, cx, len, cy]⟩

def Bound (ctx : Context) (n : Nat) (Γ : Core.Ctx) : Prop :=
  ∀ name i t, ctx name = some (i, t) → i < n ∧ Γ i = some t.core

theorem Bound.after {api : API} {body : List Inst} {ctx : Context} {n : Nat} {Γ Δ : Core.Ctx}
    (b : Bound ctx n Γ) (h : Checked api body n Γ Δ) :
    Bound ctx (n + body.length) Δ := by
  intro name i t get
  obtain ⟨lt, eq⟩ := b name i t get
  obtain ⟨_, _, _, ok⟩ := h
  exact ⟨Nat.lt_add_right _ lt, (check_earlier api ok lt).trans eq⟩

theorem Bound.bind {ctx : Context} {n i : Nat} {t : Ty} {Γ : Core.Ctx}
    (b : Bound ctx n Γ) (name : String) (lt : i < n) (get : Γ i = some t.core) :
    Bound (extend ctx name (i, t)) n Γ := by
  intro x j u h
  by_cases e : x = name
  · subst x
    simp [extend] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨lt, get⟩
  · exact b x j u (by simpa [extend, e] using h)

mutual
  theorem lower_checked {api : API} (e : Expr) {ctx : Context} {n : Nat} {Γ : Core.Ctx}
      {c : Code} (b : Bound ctx n Γ) (h : lower api ctx n e = some c) :
      ∃ Δ, Checked api c.body n Γ Δ ∧ c.output < n + c.body.length ∧
        Δ c.output = some c.ty.core := by
    cases e with
    | ref name =>
      simp [lower, Option.bind_eq_some_iff] at h
      obtain ⟨i, t, hx, rfl⟩ := h
      exact ⟨Γ, ⟨[], rfl, rfl, rfl⟩, b name i t hx⟩
    | localDef name init rest =>
      rw [lower] at h
      split at h
      · simp [Option.bind_eq_some_iff] at h
        obtain ⟨x, hx, y, hy, rfl⟩ := h
        obtain ⟨Δ, a, lt, tx⟩ := lower_checked init b hx
        obtain ⟨Θ, c, endLt, ty⟩ := lower_checked rest ((b.after a).bind name lt tx) hy
        exact ⟨Θ, a.append c, by simpa [Nat.add_assoc] using endLt, ty⟩
      · contradiction
    | node p args =>
      simp [lower, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, t, ht, rfl⟩ := h
      obtain ⟨Δ, checked, inputs⟩ := lowerArgs_checked args b ha
      obtain ⟨i, ei, hi⟩ := primitive_checked inputs ht
      let Θ := Core.put Δ (n + a.body.length) (some t.core)
      have last : Checked api [⟨p, a.inputs⟩] (n + a.body.length) Δ Θ :=
        ⟨[i], by simp [ei], rfl, by simp [Core.check, hi, Θ]⟩
      exact ⟨Θ, checked.append last, by simp, by simp [Θ, Core.put]⟩
  termination_by structural e

  theorem lowerArgs_checked {api : API} (args : Args) {ctx : Context} {n : Nat}
      {Γ : Core.Ctx} {a : ArgCode} (b : Bound ctx n Γ) (h : lowerArgs api ctx n args = some a) :
      ∃ Δ, Checked api a.body n Γ Δ ∧ Inputs Δ a.inputs a.types := by
    cases args with
    | nil =>
      simp [lowerArgs] at h
      subst a
      exact ⟨Γ, ⟨[], rfl, rfl, rfl⟩, rfl⟩
    | cons first rest =>
      simp [lowerArgs, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, xs, hxs, rfl⟩ := h
      obtain ⟨Δ, a, lt, tx⟩ := lower_checked first b hx
      obtain ⟨Θ, c, typed⟩ := lowerArgs_checked rest (b.after a) hxs
      refine ⟨Θ, a.append c, ?_⟩
      obtain ⟨_, _, _, ok⟩ := c
      simp [Inputs, check_earlier api ok lt, tx]
      exact typed
  termination_by structural args
end

#print axioms lower_checked

/-- The caller's environment agrees with every initialized HIR slot. -/
def Agrees (slots : List Value) (ρ : Core.Env) : Prop :=
  ∀ i v, slots[i]? = some v → ρ i = v.bits

def SameCalls (fs : Methods) (F : Core.Calls) : Prop :=
  ∀ f args v, fs f args = some v → F f (args.map Value.bits) = v.bits

theorem Agrees.push {slots : List Value} {ρ : Core.Env} (h : Agrees slots ρ) (v : Value) :
    Agrees (slots ++ [v]) (Core.put ρ slots.length v.bits) := by
  intro i x get
  by_cases eq : i = slots.length
  · subst i
    rw [List.getElem?_concat_length] at get
    simp [Core.put, Option.some.inj get]
  · have lt := (List.getElem?_eq_some_iff.mp get).choose
    simp only [List.length_append, List.length_cons, List.length_nil] at lt
    rw [List.getElem?_append_left (by omega)] at get
    simp [Core.put, eq, h i x get]

theorem Agrees.args {slots : List Value} {ρ : Core.Env} (h : Agrees slots ρ)
    {ids : List Nat} {vs : List Value} (read : readSlots slots ids = some vs) :
    ids.map ρ = vs.map Value.bits := by
  induction ids generalizing vs with
  | nil =>
    simp [readSlots] at read
    subst vs
    rfl
  | cons i is ih =>
    simp [readSlots, Option.bind_eq_some_iff] at read
    obtain ⟨v, hv, xs, hxs, rfl⟩ := read
    simp [h i v hv, ih hxs]

theorem op_agrees (op : Op) (x y : Value) {v : Value} (ev : op.eval x y = some v) :
    op.core.eval x.bits y.bits = v.bits := by
  cases x with
  | word x =>
    cases y <;> cases op <;> simp [Op.eval] at ev <;> subst v <;> rfl
  | bit x =>
    cases y with
    | word => simp [Op.eval] at ev
    | bit y =>
      cases x <;> cases y <;> cases op <;> simp [Op.eval] at ev <;> subst v <;> rfl

theorem step_agrees {fs : Methods} {F : Core.Calls} (calls : SameCalls fs F)
    {slots : List Value} {ρ : Core.Env} (h : Agrees slots ρ) {i : Inst} {j : Core.Inst}
    {vs : List Value} {v : Value} (encoded : i.core = some j)
    (read : readSlots slots i.inputs = some vs) (ev : i.prim.eval fs vs = some v) :
    Core.run F ρ j = v.bits := by
  obtain ⟨p, ids⟩ := i
  change readSlots slots ids = some vs at read
  change p.eval fs vs = some v at ev
  cases p with
  | literal x =>
    cases ids with
    | nil =>
      simp [readSlots] at read
      subst vs
      simp [Prim.eval] at ev
      subst v
      cases x <;> simp [Inst.core] at encoded <;> subst j <;> rfl
    | cons => simp [Inst.core] at encoded
  | binary op =>
    match ids with
    | [a, b] =>
      simp [Inst.core] at encoded
      subst j
      simp [readSlots, Option.bind_eq_some_iff] at read
      obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩ := read
      change op.core.eval (ρ a) (ρ b) = _
      rw [h a x hx, h b y hy]
      exact op_agrees op x y ev
    | [] | [_] | _ :: _ :: _ :: _ => simp [Inst.core] at encoded
  | select =>
    match ids with
    | [c, a, b] =>
      simp [Inst.core] at encoded
      subst j
      simp [readSlots, Option.bind_eq_some_iff] at read
      obtain ⟨u, hu, _, ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩ := read
      cases u with
      | word => simp [Prim.eval] at ev
      | bit guard =>
        cases guard <;> simp [Prim.eval] at ev <;> subst v <;>
          simp [Core.run, h c _ hu, h a _ hx, h b _ hy, Value.bits, Core.bit]
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [Inst.core] at encoded
  | call f =>
    simp [Inst.core] at encoded
    subst j
    exact (congrArg (F f) (h.args read)).trans (calls f vs v ev)

theorem execution_agrees {fs : Methods} {F : Core.Calls} (calls : SameCalls fs F)
    {slots out : List Value} {ρ : Core.Env} (h : Agrees slots ρ) {xs : List Inst}
    {ys : List Core.Inst} (encoded : xs.mapM Inst.core = some ys)
    (exec : run fs slots xs = some out) :
    Agrees out (Core.execute F ys slots.length ρ) := by
  induction xs generalizing ys slots ρ with
  | nil =>
    simp at encoded
    simp [run] at exec
    subst ys out
    exact h
  | cons i is ih =>
    simp [Option.bind_eq_some_iff] at encoded
    obtain ⟨j, hj, rest, hrest, rfl⟩ := encoded
    simp [run, Option.bind_eq_some_iff] at exec
    obtain ⟨vs, read, v, ev, exec⟩ := exec
    rw [Core.execute, step_agrees calls h hj read ev]
    simpa using ih (h.push v) hrest exec

/-- A source term accepted by the HIR elaborator yields accepted Core code.
On related inputs and implementations, evaluation agrees at the result slot. -/
theorem source_to_core {api : API} {fs : Methods} {F : Core.Calls}
    (ok : Implements api fs) (calls : SameCalls fs F)
    {ctx : Context} {env : Scope Value} {slots : List Value} {Γ : Core.Ctx} {ρ : Core.Env}
    (b : Bound ctx slots.length Γ) (rel : Related ctx env slots) (h : Agrees slots ρ)
    {e : Expr} {c : Code} (accept : lower api ctx slots.length e = some c) :
    ∃ code Δ v, c.body.mapM Inst.core = some code ∧
      Core.check (signatures api) code slots.length Γ = some Δ ∧
      Δ c.output = some c.ty.core ∧ eval fs env e = some v ∧ v.ty = c.ty ∧
      Core.execute F code slots.length ρ c.output = v.bits := by
  obtain ⟨Δ, ⟨code, encoded, _, check⟩, _, result⟩ := lower_checked e b accept
  obtain ⟨v, _, ev, ty, exec, _, atSlot⟩ := lower_sound ok e rel accept
  exact ⟨code, Δ, v, encoded, check, result, ev, ty,
    execution_agrees calls h encoded exec c.output v atSlot⟩

#print axioms source_to_core

end Sator.Hir
