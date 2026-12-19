import FloatExtrema

/-! A straight-line binary64 expression starts at the first argument.
    Each enclosing operation consumes the previous result, and optionally
    one input or literal. No reassociation or fused arithmetic. -/
namespace Sator.FloatSource.Machine.Chain
open Binary64

inductive Arg where
  | first | second | literal (v : Bits)
  deriving DecidableEq

inductive Binary where
  | add | sub | mul | div
  deriving DecidableEq

inductive Action where
  | binary (op : Binary) (arg : Arg)
  | neg | abs | sqrt
  deriving DecidableEq

/-- Outermost operation first, matching the source tree. -/
structure Path where
  steps : List Action
  bound : steps.length ≤ 120
  deriving DecidableEq

def Arg.value (x y : Bits) : Arg → Bits
  | .first => x
  | .second => y
  | .literal v => v

def Arg.term (a b : String) : Arg → Term
  | .first => .var 64 a
  | .second => .var 64 b
  | .literal v => .lit 64 v.toNat

def Binary.symbol : Binary → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"

def Binary.apply : Binary → Bits → Bits → Bits
  | .add => Soft64.add
  | .sub => Soft64.sub
  | .mul => Soft64.mul
  | .div => Soft64.div

def action (x y : Bits) (step : Action) (v : Bits) : Bits :=
  match step with
  | .binary o r => o.apply v (r.value x y)
  | .neg => Soft64.neg v
  | .abs => Soft64.abs v
  | .sqrt => Soft64.sqrt v

def wrap (a b : String) (step : Action) (v : Term) : Term :=
  match step with
  | .binary o r => .binary 64 o.symbol v (r.term a b)
  | .neg => .unary 64 "-" v
  | .abs => .apply 64 "abs" [v]
  | .sqrt => .apply 64 "sqrt" [v]

def expr (a b : String) (steps : List Action) := steps.foldr (wrap a b) (.var 64 a)
def result (x y : Bits) (steps : List Action) := steps.foldr (action x y) x

def argument (a b : String) : Term → Option Arg
  | .var 64 key => if key == a then some .first else if key == b then some .second else none
  | .lit 64 v => if v < 2^64 then some (.literal (bits v)) else none
  | _ => none

theorem argument_sound {a b : String} {t : Term} {r : Arg}
    (ok : argument a b t = some r) : t = r.term a b := by
  unfold argument at ok
  split at ok
  · split at ok
    · rename_i eq
      cases ok
      rw [beq_iff_eq.mp eq]; rfl
    split at ok
    · rename_i eq
      cases ok
      rw [beq_iff_eq.mp eq]; rfl
    contradiction
  · split at ok
    · rename_i bound
      cases ok
      simp [Arg.term,bits,Nat.mod_eq_of_lt bound]
    contradiction
  contradiction

def peel (a b : String) : Term → Option (Action × Term)
  | .unary 64 "-" v => some (.neg,v)
  | .apply 64 "abs" [v] => some (.abs,v)
  | .apply 64 "sqrt" [v] => some (.sqrt,v)
  | .binary 64 s v r =>
    match [Binary.add,.sub,.mul,.div].find? (·.symbol == s), argument a b r with
    | some op, some arg => some (.binary op arg,v)
    | _,_ => none
  | _ => none

theorem peel_sound {a b : String} {t v : Term} {h : Action}
    (ok : peel a b t = some (h,v)) : t = wrap a b h v := by
  unfold peel at ok
  split at ok
  · cases ok; rfl
  · cases ok; rfl
  · cases ok; rfl
  · split at ok
    · rename_i op arg found readArg
      cases ok
      have sym := List.find?_some found
      rw [argument_sound readArg,← beq_iff_eq.mp sym]
      rfl
    contradiction
  contradiction

def start (a : String) : Term → Bool
  | .var 64 key => key == a
  | _ => false

theorem start_sound {a : String} {t : Term} (ok : start a t) : t = .var 64 a := by
  unfold start at ok
  split at ok
  · rw [beq_iff_eq.mp ok]
  contradiction

def parse (a b : String) : Nat → Term → Option (List Action)
  | 0, _ => none
  | fuel+1,t =>
    if start a t then some [] else
      match peel a b t with
      | some (h,v) => (parse a b fuel v).map (h :: ·)
      | none => none

theorem parse_sound {a b : String} {t : Term} {steps : List Action} {fuel : Nat}
    (ok : parse a b fuel t = some steps) : t = expr a b steps := by
  induction fuel generalizing t steps with
  | zero => contradiction
  | succ fuel ih =>
    rw [parse] at ok
    split at ok
    · rename_i started
      cases ok
      exact start_sound started
    split at ok
    · rename_i h v peeled
      obtain ⟨tail,recursed,rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [peel_sound peeled,ih recursed]
      rfl
    contradiction

def recognize (a b : String) (t : Term) : Option Path :=
  match parse a b 121 t with
  | some steps => if h : steps.length ≤ 120 then some ⟨steps,h⟩ else none
  | none => none

theorem recognize_sound {a b : String} {t : Term} {p : Path}
    (ok : recognize a b t = some p) : t = expr a b p.steps := by
  unfold recognize at ok
  split at ok
  · rename_i steps parsed
    split at ok
    · cases ok
      exact parse_sound parsed
    contradiction
  contradiction

#print axioms recognize_sound
end Sator.FloatSource.Machine.Chain
