import Verdict

/-! Independent translation validation for OPERA's self-compiled comparison
    module. Only the closed subset below has a spelling in the Rust file. -/
namespace Sator.Bootstrap
open Core Laws Verdict

inductive Operator where
  | lt | le | gt | ge | eq | ne | band | bor | bxor

inductive Expr where
  | number (n : W)
  | boolean (b : Bool)
  | binary (op : Operator) (x y : Nat)
  | branch (c y n : Nat)

def lower : Inst → Option Expr
  | .word v => some (.number v)
  | .boolean v => some (.boolean v)
  | .select c y n => some (.branch c y n)
  | .call .. => none
  | .binary op x y => match op with
    | .lt => some (.binary .lt x y)
    | .le => some (.binary .le x y)
    | .gt => some (.binary .gt x y)
    | .ge => some (.binary .ge x y)
    | .eq => some (.binary .eq x y)
    | .ne => some (.binary .ne x y)
    | .band => some (.binary .band x y)
    | .bor => some (.binary .bor x y)
    | .bxor => some (.binary .bxor x y)
    | _ => none

def eval (env : Env) : Expr → W
  | .number v => v
  | .boolean b => bit b
  | .branch c y n => if env c = 1 then env y else env n
  | .binary op x y => match op with
    | .lt => bit (decide (env x < env y))
    | .le => bit (decide (env x ≤ env y))
    | .gt => bit (decide (env x > env y))
    | .ge => bit (decide (env x ≥ env y))
    | .eq => bit (env x == env y)
    | .ne => bit (env x != env y)
    | .band => env x &&& env y
    | .bor => env x ||| env y
    | .bxor => env x ^^^ env y

theorem lower_sound {i : Inst} {e : Expr} (ok : lower i = some e) (ρ : Env) :
    eval ρ e = run (fun _ _ => 0) ρ i := by
  cases i with
  | binary op x y => cases op <;> simp [lower] at ok <;> cases ok <;> rfl
  | _ => simp [lower] at ok <;> cases ok <;> rfl

inductive Block where
  | final (e : Expr)
  | bind (e : Expr) (next : Block)

def compile : List Inst → Option Block
  | [] => none
  | [i] => Block.final <$> lower i
  | i :: j :: rest => do
    let e ← lower i
    return .bind e (← compile (j :: rest))

def interpret : Block → Nat → Env → W
  | .final e, _, ρ => eval ρ e
  | .bind e next, k, ρ => interpret next (k+1) (put ρ k (eval ρ e))

theorem compile_sound {code : List Inst} {b : Block} (ok : compile code = some b)
    (k : Nat) (ρ : Env) :
    interpret b k ρ = execute (fun _ _ => 0) code k ρ (k + code.length - 1) := by
  induction code generalizing b k ρ with
  | nil => simp [compile] at ok
  | cons i rest ih =>
    cases h : lower i with
    | none => cases rest <;> simp [compile,h] at ok
    | some e =>
      cases rest with
      | nil =>
        simp [compile,h] at ok
        subst b
        simp [interpret, execute, put, lower_sound h]
      | cons j rest =>
        cases more : compile (j::rest) with
        | none => simp [compile,h,more] at ok
        | some next =>
          simp [compile,h,more] at ok
          subst b
          rw [interpret, lower_sound h, ih more, execute]
          rw [show k+1+(j::rest).length-1 = k+(i::j::rest).length-1 by
            simp only [List.length_cons]; omega]
          rfl

def sign : Operator → String
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="
  | .eq => "==" | .ne => "!=" | .band => "&" | .bor => "|" | .bxor => "^"

def text (last : Bool) : Expr → String
  | .number n => toString n.toNat ++ "u32"
  | .boolean b => toString b
  | .binary op x y => s!"v{x} {sign op} v{y}"
  | .branch c y n =>
    let gap := if last then "\n        " else " "
    let close := if last then "\n    }" else " }"
    s!"if v{c} " ++ "{" ++ gap ++ s!"v{y}" ++ close ++ " else {" ++ gap ++ s!"v{n}" ++ close

def render : Block → Nat → String
  | .final e, _ => "    " ++ text true e ++ "\n}\n"
  | .bind e next, k => s!"    let v{k} = {text false e};\n" ++ render next (k+1)

def moduleText (order masks : Block) : String :=
  "// Generated from opera/comparison.sator by cargo run --example bootstrap -- --write.\n" ++
  "\npub(super) fn decide_lt(v0: u32, v1: u32, v2: u32, v3: u32) -> u32 {\n" ++
  render order 4 ++
  "\npub(super) fn disjoint(v0: u32, v1: u32, v2: u32, v3: u32) -> bool {\n" ++
  render masks 4

def eligible (c : Candidate) (name : String) (out : Ty) : Bool :=
  c.root.name == name && c.root.types == [.word,.word,.word,.word] && c.root.out == out &&
  c.target.arity == 4 && c.target.output == 4 + c.target.code.length - 1 &&
  c.book.defs.map (·.name) == ["decide_lt","disjoint"] &&
  c.book.laws.map (·.name) == ["ordered_sound","masks_sound"]

def checkModule (a b : Candidate) (file : String) : Bool :=
  eligible a "decide_lt" .word && eligible b "disjoint" .bit &&
  match compile a.target.code, compile b.target.code with
  | some x, some y => file == moduleText x y
  | _, _ => false

def Agrees (c : Candidate) (x : Block) : Prop :=
  ∀ ρ, Models (CAbi.context c.root.types) ρ → interpret x 4 ρ = result c.root.body ρ

theorem agrees {i : Input} {d : Data} {c : Candidate} {x : Block} {name : String} {t : Ty}
    (ok : Accepted i d c) (sig : eligible c name t) (code : compile c.target.code = some x) :
    Agrees c x := by
  simp only [eligible, Bool.and_eq_true, beq_iff_eq] at sig
  intro ρ good
  rw [ok.2.2.1 ρ good, compile_sound code]
  unfold result
  rw [sig.1.1.2, sig.1.1.1.2]

theorem module_sound {sources contracts : List String} {d e : Data} {a b : Candidate} {file : String}
    (order : Accepted ⟨sources,contracts,"decide_lt"⟩ d a)
    (masks : Accepted ⟨sources,contracts,"disjoint"⟩ e b) (ok : checkModule a b file) :
    ∃ x y, file = moduleText x y ∧ Agrees a x ∧ Agrees b y ∧
      ∀ m ∈ a.book.laws, Holds (Models (CAbi.context m.types)) m.body := by
  obtain ⟨_,_,_,_,_,_,_,_,laws,_⟩ := accepted_sound order
  unfold checkModule at ok
  cases hx : compile a.target.code <;> cases hy : compile b.target.code <;>
    simp [hx,hy] at ok
  exact ⟨_,_,ok.2,agrees order ok.1.1 hx,agrees masks ok.1.2 hy,laws⟩

end Sator.Bootstrap

#print axioms Sator.Bootstrap.module_sound
