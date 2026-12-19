import Core

/-!
Scalar interoperability. Both C and Rust hosts provide the target C ABI.
A host transition assumes a matching scalar signature, memory safety and a
normal return without unwinding. The entire abstract world is observable.
-/
namespace Sator.Interop

open Sator.Core

def exported (s : String) := "st_" ++ s

theorem export_injective (x y : String) : exported x = exported y ↔ x = y :=
  String.append_right_inj _

def normalize : Ty → W → W
  | .word, w => w
  | .bit, w => if w = 0 then 0 else 1

theorem normalize_well (t : Ty) (w : W) : Well t (normalize t w) := by
  cases t
  · trivial
  · simp only [normalize, Well]
    split <;> simp

theorem normalize_preserves {t : Ty} {w : W} (h : Well t w) : normalize t w = w := by
  cases t
  · rfl
  · rcases h with rfl | rfl <;> simp [normalize]

def pack : List Ty → List W → Option (List W)
  | [], [] => some []
  | t :: ts, w :: ws => do
    let tail ← pack ts ws
    return normalize t w :: tail
  | _, _ => none

theorem pack_sound {ts : List Ty} {raw args : List W}
    (h : pack ts raw = some args) : ArgTypes ts args ∧ raw.length = ts.length := by
  induction ts generalizing raw args with
  | nil =>
    cases raw with
    | nil =>
      simp [pack] at h
      subst args
      exact ⟨.nil, rfl⟩
    | cons => simp [pack] at h
  | cons t ts ih =>
    cases raw with
    | nil => simp [pack] at h
    | cons w ws =>
      simp [pack, Option.bind_eq_some_iff] at h
      obtain ⟨ys, hy, rfl⟩ := h
      obtain ⟨typed, len⟩ := ih hy
      exact ⟨.cons (normalize_well t w) typed, by simp [len]⟩

theorem pack_preserves {ts : List Ty} {ws : List W} (h : ArgTypes ts ws) :
    pack ts ws = some ws := by
  induction h with
  | nil => rfl
  | cons good _ ih => simp [pack, ih, normalize_preserves good]

/-- Unsigned C arithmetic on an ABI with 32-bit unsigned int. -/
theorem unsigned_arithmetic (x y : W) :
    (Op.add.eval x y).toNat = (x.toNat + y.toNat) % 2^32 ∧
    (Op.sub.eval x y).toNat = ((2^32 - y.toNat) + x.toNat) % 2^32 ∧
    (Op.mul.eval x y).toNat = (x.toNat * y.toNat) % 2^32 :=
  ⟨BitVec.toNat_add x y, BitVec.toNat_sub x y, BitVec.toNat_mul x y⟩

structure Import where
  symbol : String
  args : List Ty
  result : Ty

structure Event where
  symbol : String
  args : List W
  reply : W

structure World (σ : Type) where
  state : σ
  history : List Event

abbrev Host (σ : Type) := String → List W → σ → W × σ

def invoke (host : Host σ) (i : Import) (inputs : List W) (w : World σ) :
    Option (W × World σ) := do
  let args ← pack i.args inputs
  let (reply, next) := host i.symbol args w.state
  return (normalize i.result reply, ⟨next, w.history ++ [⟨i.symbol, args, reply⟩]⟩)

/-- An import forwards exactly one ordered argument list, adds exactly one
observation and normalizes the reply even for a noncanonical foreign Boolean. -/
theorem import_sound {host : Host σ} {i : Import} {inputs : List W} {w : World σ}
    (h : ArgTypes i.args inputs) {reply : W} {next : σ}
    (hostStep : host i.symbol inputs w.state = (reply, next)) :
    invoke host i inputs w =
      some (normalize i.result reply, ⟨next, w.history ++ [⟨i.symbol, inputs, reply⟩]⟩) ∧
    Well i.result (normalize i.result reply) :=
  ⟨by simp [invoke, pack_preserves h, hostStep], normalize_well _ _⟩

/-- Local calls are specified by a dispatcher that can itself invoke imports.
Arguments are previously evaluated slots, never unevaluated C expressions. -/
abbrev Local (σ : Type) := Nat → List W → World σ → Option (W × World σ)

inductive Rhs where
  | literal (v : W)
  | binary (op : Op) (left right : Nat)
  | foreign (i : Import) (args : List Nat)
  | call (id : Nat) (args : List Nat)

def rhs (host : Host σ) (localCall : Local σ) (env : Env) (w : World σ) :
    Rhs → Option (W × World σ)
  | .literal v => some (v, w)
  | .binary op a b => some (op.eval (env a) (env b), w)
  | .foreign i args => invoke host i (args.map env) w
  | .call f args => localCall f (args.map env) w

/-- Source blocks return a slot's value, possibly after binding an expression
or selecting an effectful branch. Scratch values are kept in the numbered
environment, with lexical accessibility checked separately. -/
inductive Block where
  | yield (slot : Nat)
  | bind (slot : Nat) (x : Rhs) (rest : Block)
  | choose (condition destination : Nat) (yes no rest : Block)

def source (host : Host σ) (localCall : Local σ) :
    Block → Env → World σ → Option (W × Env × World σ)
  | .yield slot, env, w => some (env slot, env, w)
  | .bind slot x rest, env, w => do
    let (v, after) ← rhs host localCall env w x
    source host localCall rest (put env slot v) after
  | .choose cond slot yes no rest, env, w => do
    let (v, out, after) ← if env cond = 0 then source host localCall no env w
      else source host localCall yes env w
    source host localCall rest (put out slot v) after

/-- The statements modeled here assign or copy a scalar, sequence complete
expressions or branch. A branch writes its join variable in the selected arm. -/
inductive Statement where
  | assign (dst : Nat) (x : Rhs)
  | copy (dst src : Nat)
  | seq (first rest : Statement)
  | branch (cond : Nat) (yes no : Statement)

def perform (host : Host σ) (localCall : Local σ) :
    Statement → Env → World σ → Option (Env × World σ)
  | .assign dst x, env, w => do
    let (v, after) ← rhs host localCall env w x
    return (put env dst v, after)
  | .copy dst src, env, w => some (put env dst (env src), w)
  | .seq first rest, env, w => do
    let (out, after) ← perform host localCall first env w
    perform host localCall rest out after
  | .branch cond yes no, env, w =>
    if env cond ≠ 0 then perform host localCall yes env w
    else perform host localCall no env w

def emit (dst : Nat) : Block → Statement
  | .yield slot => .copy dst slot
  | .bind slot x rest => .seq (.assign slot x) (emit dst rest)
  | .choose cond slot yes no rest =>
    .seq (.branch cond (emit slot yes) (emit slot no)) (emit dst rest)

theorem emission_preserves (host : Host σ) (localCall : Local σ)
    (block : Block) (dst : Nat) (env : Env) (w : World σ) :
    perform host localCall (emit dst block) env w =
      (source host localCall block env w).map (fun (v, out, after) => (put out dst v, after)) := by
  induction block generalizing dst env w with
  | yield => rfl
  | bind slot x rest ih =>
    cases step : rhs host localCall env w x with
    | none => simp [source, emit, perform, step]
    | some r =>
      obtain ⟨value, next⟩ := r
      simp [source, emit, perform, step, ih]
  | choose cond slot yes no rest iy ino ir =>
    by_cases zero : env cond = 0
    · cases step : source host localCall no env w with
      | none => simp [source, emit, perform, zero, ino, step]
      | some r =>
        obtain ⟨v, out, after⟩ := r
        simp [source, emit, perform, zero, ino, step, ir]
    · change env cond ≠ 0#32 at zero
      cases step : source host localCall yes env w with
      | none => simp [source, emit, perform, zero, iy, step]
      | some r =>
        obtain ⟨v, out, after⟩ := r
        simp [source, emit, perform, zero, iy, step, ir]

def params (args : List W) : Env := fun i => args[i]?.getD 0

def entry (host : Host σ) (localCall : Local σ) (types : List Ty) (result : Ty)
    (block : Block) (dst : Nat) (raw : List W) (w : World σ) : Option (W × World σ) := do
  let args ← pack types raw
  let (out, after) ← perform host localCall (emit dst block) (params args) w
  return (normalize result (out dst), after)

/-- A correctly typed method with a normal return preserves the result and
the entire state and trace of foreign calls at its exported entry. -/
theorem export_sound {host : Host σ} {localCall : Local σ} {types : List Ty}
    {result : Ty} {block : Block} {dst : Nat} {raw args : List W} {w after : World σ}
    (packed : pack types raw = some args) {v : W} {out : Env}
    (returned : source host localCall block (params args) w = some (v, out, after))
    (typed : Well result v) :
    entry host localCall types result block dst raw w = some (v, after) := by
  simp [entry, packed, emission_preserves, returned, put, normalize_preserves typed]

#print axioms export_injective
#print axioms unsigned_arithmetic
#print axioms pack_sound
#print axioms import_sound
#print axioms emission_preserves
#print axioms export_sound

end Sator.Interop
