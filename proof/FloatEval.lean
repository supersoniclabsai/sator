import FloatSource

/-! Total bounded interpretation. A budget exhaustion rejects the observation.
    The selected contract clauses are checked on the same concrete arguments. -/
namespace Sator.FloatSource
open Binary64

abbrev Env := List (String × Nat)
abbrev Eval := StateT Nat (Except String)

def tick : Eval Unit := do
  let n ← get
  if n == 0 then throw "binary64 work budget exhausted"
  set (n-1)

def bits (v : Nat) : Bits := BitVec.ofNat 64 v

def parseValue (w : Nat) (s : String) : Option Nat := do
  if w == 64 then return (← Soft64.decimal s).toNat
  if w == 0 then
    guard (s == "0" || s == "1")
  guard (s.length ≤ 10)
  let n ← s.toNat?
  guard (n < 2^32)
  return n

def observable (w n : Nat) := if w == 64 then (observe (bits n)).toNat else n

def fop (op : String) (x y : Bits) : Option Nat :=
  match op with
  | "+" => some (Soft64.add x y).toNat
  | "-" => some (Soft64.sub x y).toNat
  | "*" => some (Soft64.mul x y).toNat
  | "/" => some (Soft64.div x y).toNat
  | "%" => some (Soft64.rem x y).toNat
  | "==" => some (Soft64.equal x y).toNat
  | "!=" => some (!Soft64.equal x y).toNat
  | "<" => some (Soft64.less x y).toNat
  | ">" => some (Soft64.less y x).toNat
  | "<=" => some (Soft64.less x y || Soft64.equal x y).toNat
  | ">=" => some (Soft64.less y x || Soft64.equal x y).toNat
  | _ => none

def wordOp (op : String) (x y : Nat) : Option Nat :=
  match op with
  | "+" => some ((x+y)%2^32)
  | "-" => some ((x+2^32-y)%2^32)
  | "*" => some ((x*y)%2^32)
  | "/" => if y == 0 then none else some (x/y)
  | "%" => if y == 0 then none else some (x%y)
  | "&" | "&&" => some (x &&& y)
  | "|" | "||" => some (x ||| y)
  | "^" => some (x ^^^ y)
  | "<<" => some ((x <<< (y % 32)) % 2^32)
  | ">>" => some (x >>> (y % 32))
  | "==" => some (x == y).toNat
  | "!=" => some (x != y).toNat
  | "<" => some (decide (x < y)).toNat
  | ">" => some (decide (x > y)).toNat
  | "<=" => some (decide (x ≤ y)).toNat
  | ">=" => some (decide (x ≥ y)).toNat
  | _ => none

def builtin (op : String) (w : Nat) (xs : List Nat) : Option Nat :=
  match op, xs with
  | "double", [v] | "F64", [v] => if w == 64 then some v else some (Soft64.ofWord v).toNat
  | "word", [v] | "U32", [v] => if w == 64 then some (Soft64.toWord (bits v)) else some v
  | "bits_lo", [v] => some (observable 64 v % 2^32)
  | "bits_hi", [v] => some (observable 64 v / 2^32)
  | "as_double", [lo,hi] => some (lo + 2^32*hi)
  | "sqrt", [v] => some (Soft64.sqrt (bits v)).toNat
  | "abs", [v] => some (Soft64.abs (bits v)).toNat
  | "min", [a,b] => if w == 64 then some (Soft64.minimum (bits a) (bits b)).toNat else some (min a b)
  | "max", [a,b] => if w == 64 then some (Soft64.maximum (bits a) (bits b)).toNat else some (max a b)
  | _, _ => none

abbrev Invoke := Nat → List Nat → Eval Nat

def evaluate (call : Invoke) : Nat → Env → Term → Eval Nat
  | 0, _, _ => throw "binary64 expression budget exhausted"
  | fuel+1, env, e => do
    tick
    let sub := evaluate call fuel env
    match e with
    | .lit _ n => return n
    | .var _ key =>
      let some n := env.lookup key | throw "unbound local"
      return n
    | .unary w _ x =>
      let n ← sub x
      if w == 64 then return (Soft64.neg (bits n)).toNat
      if w == 32 then return (2^32-n)%2^32
      return 1-n
    | .binary _ op x y =>
      let a ← sub x
      if op == "&&" && a == 0 then return 0
      if op == "||" && a == 1 then return 1
      let b ← sub y
      let result := if x.ty == 64 then fop op (bits a) (bits b) else wordOp op a b
      let some n := result | throw "invalid arithmetic or zero integer divisor"
      return n
    | .apply _ "select" [c,x,y] => if (← sub c) == 1 then sub x else sub y
    | .apply _ op args =>
      let x::_ := args | throw "missing operand"
      let some n := builtin op x.ty (← args.mapM sub) | throw "unsupported binary64 builtin"
      return n
    | .call _ id args => call id (← args.mapM sub)

def execute (call : Invoke) : Tree → Env → Eval Nat
  | .ret x, env => evaluate call 128 env x
  | .bind key x next, env => do
    let n ← evaluate call 128 env x
    execute call next ((key,n)::env)
  | .branch c a b, env => do
    if (← evaluate call 128 env c) == 1 then execute call a env else execute call b env

def invoke (fs : List Function) : Nat → Invoke
  | 0, _, _ => throw "binary64 call depth exceeded"
  | depth+1, id, args => do
    let some f := fs[id]? | throw "invalid call"
    unless f.decl.args.length == args.length do throw "call arity mismatch"
    execute (invoke fs depth) f.body ((f.decl.args.map Prod.fst).zip args)

def applyMethod (fs : List Function) (f : Function) (args : List Nat) : Except String Nat :=
  (execute (invoke fs 128) f.body ((f.decl.args.map Prod.fst).zip args)).run' 100000

def holds (p : Program) (entry : Function) (args : List Nat) (law : Function) : Bool :=
  law.decl.args.map Prod.snd == entry.decl.args.map Prod.snd &&
  (applyMethod p.defs law args).toOption == some 1

def arguments (entry : Function) (raw : List String) : Option (List Nat) := do
  guard (raw.length == entry.decl.args.length)
  (entry.decl.args.zip raw).mapM (fun ((_,w),s) => parseValue w s)

end Sator.FloatSource
