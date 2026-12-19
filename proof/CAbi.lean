import HirCore
import Interop

/-! Pure linked scalar method, C ABI export and deterministic source text.
    A C compiler and its platform ABI are separate trust boundaries. -/
namespace Sator.CAbi

open Sator.Core Sator.Interop

abbrev noImports : Signatures := fun _ => none
abbrev noCalls : Calls := fun _ _ => 0

theorem closed : Realizes noImports noCalls := by
  intro _ _ _ _ h
  contradiction

def context (types : List Ty) : Ctx := fun i => types[i]?

theorem arg_slots {types : List Ty} {args : List W} (typed : ArgTypes types args) :
    Models (context types) (params args) := by
  induction typed with
  | nil => intro i t h; simp [context] at h
  | cons ok _ ih =>
    intro i t h
    cases i with
    | zero =>
      simp [context] at h
      subst t
      exact ok
    | succ i => exact ih i t h

/-- Call-free checking rules out the call case below. It is kept to make
    the syntactic translation total, with no default literal or slot. -/
def bindSlot (dst : Nat) (tail : Block) : Inst → Block
  | .word w => .bind dst (.literal w) tail
  | .boolean b => .bind dst (.literal (bit b)) tail
  | .binary op a b => .bind dst (.binary op a b) tail
  | .select c a b => .choose c dst (.yield a) (.yield b) tail
  | .call i args => .bind dst (.call i args) tail

def block : List Inst → Nat → Nat → Block
  | [], _, r => .yield r
  | i :: is, dst, r => bindSlot dst (block is (dst+1) r) i

theorem one (host : Host σ) (calls : Local σ) (w : World σ) (i : Inst)
    (dst : Nat) (tail : Block) {Γ : Ctx} {ρ : Env} {t : Ty}
    (m : Models Γ ρ) (checkOne : infer noImports Γ i = some t) :
    source host calls (bindSlot dst tail i) ρ w =
      source host calls tail (put ρ dst (run noCalls ρ i)) w := by
  cases i with
  | call => simp [infer, noImports] at checkOne
  | select c a b =>
    simp only [infer] at checkOne
    split at checkOne
    · rename_i h
      rcases m c .bit h.1 with eq | eq <;> simp [bindSlot, source, run, eq]
    · contradiction
  | _ => rfl

theorem source_agrees (host : Host σ) (calls : Local σ) (w : World σ)
    (body : List Inst) (r : Nat) {n : Nat} {Γ Δ : Ctx} {ρ : Env}
    (m : Models Γ ρ) (checked : check noImports body n Γ = some Δ) :
    source host calls (block body n r) ρ w =
      some (execute noCalls body n ρ r, execute noCalls body n ρ, w) := by
  induction body generalizing n Γ ρ with
  | nil => rfl
  | cons i rest ih =>
    cases ok : infer noImports Γ i with
    | none => simp [check, ok] at checked
    | some u =>
      rw [block, one host calls w i _ _ m ok, execute]
      apply ih (Γ := put Γ n (some u)) _ (by simpa [check, ok] using checked)
      exact check_sound closed [i] m (by simp [check, ok])

def exportedCall (host : Host σ) (calls : Local σ) (w : World σ)
    (types : List Ty) (body : List Inst) (r : Nat) (ret : Ty) (raw : List W) :=
  entry host calls types ret (block body types.length r) (types.length + body.length) raw w

theorem abi (host : Host σ) (calls : Local σ) (w : World σ)
    {types : List Ty} {body : List Inst} {r : Nat} {ret : Ty} {Δ : Ctx} {raw args : List W}
    (checked : check noImports body types.length (context types) = some Δ)
    (result : Δ r = some ret) (packed : pack types raw = some args) :
    exportedCall host calls w types body r ret raw =
      some (execute noCalls body types.length (params args) r, w) := by
  have m := arg_slots (pack_sound packed).1
  exact export_sound packed (source_agrees host calls w body r m checked)
    (valid_output closed body m checked result)

def typed (slots : List Hir.Value) := slots.map (fun v => v.ty.core)
def arguments (slots : List Hir.Value) := slots.map Hir.Value.bits

theorem hir_args (slots : List Hir.Value) : ArgTypes (typed slots) (arguments slots) := by
  induction slots with
  | nil => exact .nil
  | cons v rest ih =>
    cases v with
    | word => exact .cons trivial ih
    | bit b => exact .cons (bit_well b) ih

theorem hir_agreement (slots : List Hir.Value) : Hir.Agrees slots (params (arguments slots)) := by
  intro i v member
  simp [params, arguments, List.getElem?_map, member]

abbrev noMethods : Hir.API := fun _ => none
abbrev noImpl : Hir.Methods := fun _ _ => none

/-- A scalar HIR expression with no outstanding calls. A translation that
    inlines methods first must additionally establish that inlining agrees. -/
theorem source_to_export (host : Host σ) (calls : Local σ) (w : World σ)
    {ctx : Hir.Context} {env : Hir.Scope Hir.Value} {slots : List Hir.Value}
    {e : Hir.Expr} {c : Hir.Code}
    (bound : Hir.Bound ctx slots.length (context (typed slots)))
    (related : Hir.Related ctx env slots)
    (accepted : Hir.lower noMethods ctx slots.length e = some c) :
    ∃ body v, c.body.mapM Hir.Inst.core = some body ∧ Hir.eval noImpl env e = some v ∧
      v.ty = c.ty ∧
      exportedCall host calls w (typed slots) body c.output c.ty.core (arguments slots) =
        some (v.bits, w) := by
  have ok : Hir.Implements noMethods noImpl := by
    intro _ _ _ h
    contradiction
  have same : Hir.SameCalls noImpl noCalls := by
    intro _ _ _ h
    contradiction
  obtain ⟨body, Δ, v, code, checkBody, out, ev, ty, value⟩ :=
    Hir.source_to_core ok same bound related (hir_agreement slots) accepted
  have count : (typed slots).length = slots.length := by simp [typed]
  have checked : check noImports body (typed slots).length (context (typed slots)) = some Δ := by
    rw [count]
    exact checkBody
  refine ⟨body, v, code, ev, ty, ?_⟩
  rw [abi host calls w checked out (pack_preserves (hir_args slots)), count, value]

/-! Exact LF-terminated C source. Only numbers and constructor tags are
    needed in generated Lean input. The spelling is supplied as code points. -/

def name (symbols : List Nat) := String.ofList (symbols.map Char.ofNat)

def operand (i : Nat) := "stv_" ++ toString i
def unsigned (v : W) := toString v.toNat ++ "u"

def infixOp : Op → String
  | .add => "+" | .sub => "-" | .mul => "*"
  | .band => "&" | .bor => "|" | .bxor => "^"
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

def binary (op : Op) (x y : Nat) :=
  operand x ++ " " ++ infixOp op ++ " " ++ operand y

def mux (c a b : Nat) := operand c ++ " ? " ++ operand a ++ " : " ++ operand b

def discard (i : Nat) := "  (void)" ++ operand i ++ ";\n"

def assign (i : Nat) (expr : String) :=
  "  uint32_t " ++ operand i ++ " = " ++ expr ++ ";\n" ++ discard i

def finish (i : Nat) := "  return " ++ operand i ++ ";\n}\n"

def rhsText : Inst → String
  | .word v => unsigned v
  | .boolean b => unsigned (bit b)
  | .binary op a b => binary op a b
  | .select c a b => mux c a b
  | .call .. => "#error unresolved call"

def numbered : List Inst → Nat → Nat → String
  | [], _, r => finish r
  | i :: rest, n, r => assign n (rhsText i) ++ numbered rest (n+1) r

def blockText : Block → Option String
  | .yield r => some (finish r)
  | .bind n (.literal w) tail =>
      (blockText tail).map (fun rest => assign n (unsigned w) ++ rest)
  | .bind n (.binary op a b) tail =>
      (blockText tail).map (fun rest => assign n (binary op a b) ++ rest)
  | .choose guard n (.yield a) (.yield b) tail =>
      (blockText tail).map (fun rest => assign n (mux guard a b) ++ rest)
  | _ => none

theorem exact_lines (body : List Inst) (r : Nat) {n : Nat} {Γ Δ : Ctx}
    (checked : check noImports body n Γ = some Δ) :
    blockText (block body n r) = some (numbered body n r) := by
  induction body generalizing n Γ with
  | nil => rfl
  | cons i rest ih =>
    cases ok : infer noImports Γ i with
    | none => simp [check, ok] at checked
    | some t =>
      have tail := ih (n := n+1) (Γ := put Γ n (some t)) (by simpa [check, ok] using checked)
      cases i with
      | call => simp [infer, noImports] at ok
      | _ => simp [block, bindSlot, blockText, tail, numbered, rhsText]

def signature (types : List Ty) : String :=
  if types.isEmpty then "void"
  else String.intercalate ", " ((List.range types.length).map (fun i => "uint32_t " ++ operand i))

def prepare : List Ty → Nat → String
  | [], _ => ""
  | t :: rest, n =>
    (match t with
     | .word => ""
     | .bit => "  " ++ operand n ++ " = " ++ operand n ++ " != 0u;\n") ++
    discard n ++ prepare rest (n+1)

def header (label : String) (types : List Ty) :=
  "#include <stdint.h>\n#include <limits.h>\n" ++
  "_Static_assert(CHAR_BIT == 8 && UINT_MAX == 4294967295u && sizeof(uint32_t) == 4, \"32-bit ABI required\");\n" ++
  "#ifdef " ++ exported label ++ "\n#error export macro collision\n#endif\n\n" ++
  "uint32_t " ++ exported label ++ "(" ++ signature types ++ ") {\n" ++ prepare types 0

def text (label : String) (types : List Ty) (body : List Inst) (r : Nat) :=
  header label types ++ numbered body types.length r

def utf8 (s : String) : List Nat := s.toUTF8.data.toList.map UInt8.toNat
def bytes (label : String) (types : List Ty) (body : List Inst) (r : Nat) :=
  utf8 (text label types body r)

/-- Exact observed source bytes and the observable world at return. This
    statement does not model a third-party C compiler or platform loader. -/
theorem artifact (host : Host σ) (calls : Local σ) (w : World σ)
    {label actual : String} {types : List Ty} {body : List Inst} {r : Nat} {ret : Ty}
    {Δ : Ctx} {args : List W}
    (checked : check noImports body types.length (context types) = some Δ)
    (result : Δ r = some ret) (typedArgs : ArgTypes types args)
    (same : text label types body r = actual) :
    utf8 actual = bytes label types body r ∧
    blockText (block body types.length r) = some (numbered body types.length r) ∧
    exportedCall host calls w types body r ret args =
      some (execute noCalls body types.length (params args) r, w) := by
  subst actual
  exact ⟨rfl, exact_lines body r checked, abi host calls w checked result (pack_preserves typedArgs)⟩

#print axioms source_agrees
#print axioms abi
#print axioms source_to_export
#print axioms exact_lines
#print axioms artifact

end Sator.CAbi
