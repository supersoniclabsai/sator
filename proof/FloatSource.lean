import Soft64
import VerifySource

/-! Independent reader for the binary64 observation protocol. These type
    tags are local to this reader: Bool = 0, U32 = 32, F64 = 64. -/
namespace Sator.FloatSource
open VerifySource

inductive Term where
  | lit (w n : Nat)
  | var (w : Nat) (name : String)
  | unary (w : Nat) (op : String) (x : Term)
  | binary (w : Nat) (op : String) (x y : Term)
  | apply (w : Nat) (op : String) (args : List Term)
  | call (w id : Nat) (args : List Term)
  deriving Inhabited

def Term.ty : Term → Nat
  | .lit w _ | .var w _ | .unary w .. | .binary w .. | .apply w .. | .call w .. => w

inductive Tree where
  | bind (name : String) (x : Term) (rest : Tree)
  | ret (x : Term)
  | branch (c : Term) (yes no : Tree)
  deriving Inhabited

structure Function where
  decl : Decl
  body : Tree

structure Program where
  defs : List Function
  laws : List Function

def wordLiteral (s : String) : Option Nat := do
  guard (s.length ≤ 32)
  if s.startsWith "0x" || s.startsWith "0X" then
    guard (s.length > 2)
    let mut n := 0
    for c in (s.drop 2).toString.toLower.toList do
      let some digit := "0123456789abcdef".toList.idxOf? c | none
      n := 16*n + digit
    guard (n < 2^32)
    return n
  let n ← s.toNat?
  guard (n < 2^32)
  return n

/-- The unsigned significand and number of fractional decimal places.
    A leading minus is a separate unary operation, including for zero. -/
def decimalParts (token : String) (direct : Bool) : Option (Nat × Nat) := do
  let raw ← if token.endsWith "_f64" then some (token.dropEnd 4).toString
    else if token.endsWith "f64" then some (token.dropEnd 3).toString
    else if direct then some token else none
  guard (raw.utf8ByteSize ≤ 1200)
  let [a,b] := raw.splitOn "." | none
  guard (!a.isEmpty && !b.isEmpty && a.toList.all Char.isDigit && b.toList.all Char.isDigit)
  return (← (a ++ b).toNat?, b.length)

def finiteLiteral (v : Binary64.Bits) : Option Nat :=
  if Soft64.infinite v then none else some v.toNat

def unsignedLiteral (n d : Nat) : Option Term :=
  (finiteLiteral (Soft64.ratio false n d)).map (.lit 64)

def decimalLiteral (token : String) (direct : Bool) : Option Term :=
  (decimalParts token direct).bind fun p => unsignedLiteral (p.1 * Soft64.scale) (10^p.2)

def intrinsic (op : String) (ts : List Nat) : Option Nat :=
  match op, ts with
  | "double", [32] | "F64", [32] | "F64", [64] | "as_double", [32,32]
  | "sqrt", [64] | "abs", [64] => some 64
  | "bits_lo", [64] | "bits_hi", [64] | "word", [64] | "U32", [64] | "U32", [32] => some 32
  | "min", [a,b] | "max", [a,b] => if a == b && a != 0 then some a else none
  | "select", [0,a,b] => if a == b then some a else none
  | _, _ => none

def precedence (op : String) : Option Nat :=
  if ["/","%"].contains op then some 10
  else if ["<<",">>"].contains op then some 8
  else (kernelBin op).map Prod.snd

def binaryType (op : String) (a b : Nat) : Option Nat := do
  guard (a == b)
  match op with
  | "==" | "!=" => return 0
  | ">" | ">=" | "<" | "<=" => guard (a != 0); return 0
  | "&&" | "||" => guard (a == 0); return 0
  | "|" | "&" | "^" => guard (a != 64); return a
  | "<<" | ">>" => guard (a == 32); return a
  | "+" | "-" | "*" => guard (a != 0); return a
  | "/" | "%" => guard (a != 0); return a
  | _ => none

-- The compiler parses runs of infix operators iteratively. Bound their
-- resulting left spine as well as the recursive parser depth. This is
-- the same depth available to evaluate, including in unselected methods.
def Term.within : Nat → Term → Bool
  | 0, _ => false
  | _+1, .lit .. | _+1, .var .. => true
  | d+1, .unary _ _ x => x.within d
  | d+1, .binary _ _ x y => x.within d && y.within d
  | d+1, .apply _ _ xs | d+1, .call _ _ xs => xs.all (·.within d)

mutual
partial def parseTerm (minimum depth : Nat) : Parser Term := do
  if depth ≥ 48 then throw "binary64 expression too deep"
  let mut x ← parseAtom (depth+1)
  -- Distinguish sequential arithmetic from nesting. Leave the original
  -- recursive limit in force and reject trailing operators explicitly.
  for i in [:121] do
    let op ← peek
    let some prec := precedence op | break
    if prec < minimum then break
    if i ≥ 120 || (i ≥ 48 && x.ty != 64) then throw "too many binary64 operators"
    discard pop
    let y ← parseTerm (prec+1) (depth+1)
    let some w := binaryType op x.ty y.ty | throw "unsupported binary64 operands"
    x := .binary w op x y
  if depth == 0 && !x.within 128 then throw "binary64 expression exceeds evaluation depth"
  return x

partial def parseAtom (depth : Nat) : Parser Term := do
  let token ← pop
  if token == "(" then
    let x ← parseTerm 1 depth
    need ")"
    return x
  if token == "true" || token == "false" then return .lit 0 (if token == "true" then 1 else 0)
  if token == "!" || token == "-" then
    let x ← parseTerm 11 depth
    unless (token == "!") == (x.ty == 0) do throw "invalid unary argument"
    return .unary x.ty token x
  if token.toList.head?.any Char.isDigit then
    if let some n := wordLiteral token then return .lit 32 n
    let some v := decimalLiteral token false | throw "expected a U32 or explicit F64 literal"
    return v
  unless ← accept "(" do
    let some v := (← get).locals.lookup token | throw ("unbound variable: " ++ token)
    return .var v.width token
  -- F64(decimal) parses a single contiguous fraction directly at 64 bits.
  if token == "F64" then
    let saved ← get
    let minus ← accept "-"
    if let some v := decimalLiteral (← peek) true then
      discard pop
      if ← accept ")" then
        return (if minus then .unary 64 "-" v else v)
    set saved
  let mut args := #[]
  unless ← accept ")" do
    for _ in [:65] do
      if args.size ≥ 64 then throw "too many arguments"
      args := args.push (← parseTerm 1 depth)
      if ← accept ")" then break
      need ","
  let ts := args.toList.map Term.ty
  if let some w := intrinsic token ts then return .apply w token args.toList
  let defs := (← get).defs
  let id := defs.findIdx (·.name == token)
  let some d := defs[id]? | throw ("unsupported binary64 call: " ++ token)
  unless ts == d.args.map Prod.snd do throw "call signature mismatch"
  return .call d.ret id args.toList
end

partial def parseTree (out : Nat) (law : Bool) (depth : Nat) : Parser Tree := do
  if depth ≥ 96 then throw "binary64 block too deep"
  if (← get).tokens[1]? == some "=" then
    let name ← ident
    if ((← get).locals.lookup name).isSome then throw "duplicate binding"
    need "="
    let x ← parseTerm 1 0
    newline
    modify fun s => {s with locals := (name,⟨0,x.ty,none⟩) :: s.locals}
    return .bind name x (← parseTree out law (depth+1))
  if ← accept "if" then
    let c ← parseTerm 1 0
    unless c.ty == 0 do throw "expected Bool condition"
    newline
    let outer := (← get).locals
    let yes ← parseTree out law (depth+1)
    modify fun s => {s with locals := outer}
    need "else"
    newline
    let no ← parseTree out law (depth+1)
    need "end"
    newline
    return .branch c yes no
  unless law do need "return"
  let x ← parseTerm 1 0
  unless x.ty == out do throw "wrong binary64 result type"
  newline
  return .ret x

def method (defs : List Decl) (d : Decl) : R Function := do
  let parse : Parser Tree := do
    for (key,w) in d.args do
      unless ← allowedName key do throw "reserved argument name"
      modify fun s => {s with locals := (key,⟨0,w,none⟩) :: s.locals}
    let tree ← parseTree d.ret d.law 0
    need "end"
    lines
    unless (← get).tokens.isEmpty do throw "trailing binary64 input"
    return tree
  return ⟨d, ← parse.run' {kernel := true, binary64 := true, tokens := d.tokens, defs}⟩

def read (sources contracts : List String) : R Program := do
  let load := fun role (src : String) => do
    (headers role).run' {tokens := ← tokenize src true, binary64 := true}
  let defs := (← sources.mapM (load .source)).flatten
  let laws := (← contracts.mapM (load .contract)).flatten
  if defs.isEmpty || defs.any (!·.kernel) then throw "expected kernel definitions"
  if !contracts.isEmpty && laws.isEmpty then throw "empty binary64 specification"
  let names := (defs ++ laws).map Decl.name
  if names.length > 256 || names.eraseDups.length != names.length then
    throw "too many or duplicate declarations"
  return ⟨← defs.mapM (method defs), ← laws.mapM (method defs)⟩

end Sator.FloatSource
