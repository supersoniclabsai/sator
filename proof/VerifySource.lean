import Laws

/-! Independent scalar reader. No tokens, widths, type judgements, symbol
    tables or call graph information are obtained from OPERA. -/
namespace Sator.VerifySource
open Core Laws

abbrev R := Except String
-- Zero is Bool. Unsigned widths range from 1 through 32.
abbrev Width := Nat
def storage (w : Width) : Ty := if w == 0 then .bit else .word
def nameChar (c : Char) := c.isAlphanum || c == '_'
def reservedWidth (s : String) :=
  s.startsWith "U" && s.length > 1 && (s.drop 1).toString.toList.all Char.isDigit

def tokenizeMode (src : String) (binary64 buffers : Bool) : R (List String) := do
  let cs := src.toList.toArray
  let mut i := 0
  let mut out := #[]
  for _ in [:cs.size] do
    if i >= cs.size then break
    let c := cs[i]!
    i := i + 1
    if c == ' ' || c == '\t' then continue
    if c == '#' then
      for _ in [i:cs.size] do
        if cs[i]! == '\n' || cs[i]! == '\r' then break
        i := i+1
      continue
    if c == '\r' then
      unless cs[i]? == some '\n' do throw "bare CR"
      continue
    if buffers && c == '"' then
      let start := i
      let mut value := 0
      for _ in [i:cs.size] do
        let b := cs[i]!.toNat
        if b == 34 then break
        unless 32 ≤ b && b ≤ 126 && b != 92 && i - start < 4 do
          throw "invalid packed ASCII word"
        value := value * 256 + b
        i := i+1
      unless start < i && cs[i]? == some '"' do throw "empty or unterminated packed word"
      out := out.push (toString value)
      i := i+1
    else if nameChar c then
      let start := i-1
      for _ in [i:cs.size] do
        unless nameChar cs[i]! do break
        i := i+1
      if binary64 && c.isDigit && cs[i]? == some '.' then
        i := i+1
        for _ in [i:cs.size] do
          unless nameChar cs[i]! do break
          i := i+1
      out := out.push (String.ofList (cs.extract start i).toList)
    else
      let two := String.ofList [c,cs[i]?.getD ' ']
      if ["&&","||","==","!=","<=",">=","<<",">>"].contains two then
        out := out.push two
        i := i+1
      else if buffers && two == ".." && cs[i+1]? == some '.' then
        out := out.push "..."
        i := i+2
      else if buffers && "/%!~[]".toList.contains c then
        out := out.push (String.singleton c)
      else if "\n(),:=<>+-*&^|".toList.contains c || (binary64 && "/%!".toList.contains c) then
        out := out.push (String.singleton c)
      else throw "unsupported scalar token"
    if out.size > 100000 then throw "token limit exceeded"
  return out.toList

def tokenize (src : String) (binary64 : Bool := false) := tokenizeMode src binary64 false

structure Decl where
  name : String
  law : Bool
  kernel : Bool
  args : List (String × Width)
  ret : Width
  tokens : List String
  deriving Inhabited

structure Value where
  id : Nat
  width : Width
  bound : Option Nat := none
  deriving Inhabited

structure Reader where
  binary64 : Bool := false
  kernel : Bool := false
  tokens : List String
  defs : List Decl := []
  locals : List (String × Value) := []
  arity : Nat := 0
  code : Array Inst := #[]

abbrev Parser := StateT Reader R

def peek : Parser String := return (← get).tokens.headD ""
def pop : Parser String := do
  let s ← get
  let x :: xs := s.tokens | throw "unexpected end of source"
  set {s with tokens := xs}
  return x

def accept (x : String) : Parser Bool := do
  if (← peek) != x then return false
  discard pop
  return true

def need (s : String) : Parser Unit := do
  unless ← accept s do throw ("expected '" ++ s ++ "', got '" ++ (← peek) ++ "'")

def lines : Parser Unit :=
  modify fun s => {s with tokens := s.tokens.dropWhile (· == "\n")}

def newline : Parser Unit := do
  need "\n"
  lines

def isIdent (s : String) : Bool :=
  s.toList.head?.any (fun c => c.isAlpha || c == '_') && s.toList.all nameChar &&
    !reservedWidth s && !["def","law","extern","if","else","end","true","false","Bool"].contains s

def allowedName (s : String) : Parser Bool := do
  if !isIdent s then return false
  if !(← get).kernel then return true
  return s.length ≤ 128 && !["buffer","len","pack","float","double","bits_lo","bits_hi","bits64",
    "as_double","word","bits","as_float","abs","sqrt","min","max","select","par_map",
    "par_sum","swap","F32","F64","Unit","Tuple","Array","Mut","kernel","for","in",
    "while","return","continue","break"].contains s

def ident : Parser String := do
  let s ← pop
  unless ← allowedName s do throw ("expected identifier, got " ++ s)
  return s

def width (s : String) : R Width := do
  if s == "Bool" then return 0
  let some n := (s.drop 1).toString.toNat? | throw "unsupported scalar type"
  unless n ≥ 1 && n ≤ 32 && s == "U" ++ toString n do throw "unsupported scalar width"
  return n

def annotation : Parser Width := do
  need ":"
  if (← get).binary64 then
    if ← accept "F64" then return 64
  let .ok w := width (← pop) | throw "expected Bool or U1 through U32"
  if ((← get).kernel || (← get).binary64) && w != 0 && w != 32 then throw "unsupported kernel width"
  return w

inductive Role where | mixed | source | contract
  deriving BEq

def headers (role : Role) : Parser (List Decl) := do
  let mut decls := #[]
  lines
  for _ in [:1024] do
    if (← peek) == "" then return decls.toList
    let kernel ← accept "kernel"
    modify fun s => {s with kernel}
    let tag ← pop
    if kernel && tag != "def" then throw "expected kernel def"
    let law := tag == "law"
    unless law || tag == "def" do throw ("unsupported declaration: " ++ tag)
    if (role == .source && law) || (role == .contract && !law) then
      throw "implementation and contract declarations must be separate"
    let name ← ident
    need "("
    let mut args := #[]
    unless ← accept ")" do
      for _ in [:128] do
        let key ← ident
        if args.any (fun a : String × Width => a.1 == key) then throw "duplicate parameter"
        args := args.push (key,← annotation)
        if ← accept ")" then break
        need ","
      if args.size > 127 then throw "more than 127 parameters"
    if kernel && args.size > 64 then throw "kernel arity limit exceeded"
    let ret ← if law then pure 0 else annotation
    newline
    let ts := (← get).tokens
    let body := ts.takeWhile fun t => if kernel then t != "kernel" else t != "def" && t != "law"
    if body.isEmpty then throw "empty declaration"
    if body.length < ts.length && body.getLast? != some "\n" then throw "missing declaration separator"
    modify fun s => {s with tokens := ts.drop body.length}
    decls := decls.push (Decl.mk name law kernel args.toList ret body)
  throw "declaration limit exceeded"

def emit (i : Inst) (w : Width) : Parser Value := do
  let s ← get
  if s.code.size >= 4096 then throw "instruction limit exceeded"
  set {s with code := s.code.push i}
  return ⟨s.arity + s.code.size,w,none⟩

def literal (n w : Nat) := emit (.word (BitVec.ofNat 32 n)) w

def mask (x : Value) : Parser Value := do
  if x.width == 0 || x.width == 32 then return x
  let m ← literal (2^x.width-1) x.width
  emit (.binary .band x.id m.id) x.width

def permits (x : Value) (w : Width) : Bool :=
  x.width == w || (w != 0 && x.bound.any (· < 2^w))

def common (x y : Value) : Parser Width := do
  if permits x y.width then return y.width
  if permits y x.width then return x.width
  throw "incompatible scalar types"

def bin : String → Option (Op × Nat)
  | "*" => some (.mul,7)
  | "+" => some (.add,6)
  | "-" => some (.sub,6)
  | "&" => some (.band,4)
  | "^" => some (.bxor,3)
  | "|" => some (.bor,2)
  | "==" => some (.eq,1)
  | "!=" => some (.ne,1)
  | "<" => some (.lt,1)
  | ">" => some (.gt,1)
  | "<=" => some (.le,1)
  | ">=" => some (.ge,1)
  | _ => none

-- Kernel comparisons bind more tightly than bitwise operators.
def kernelBin : String → Option (Op × Nat)
  | "||" => some (.bor,1)
  | "&&" => some (.band,2)
  | "|" => some (.bor,3)
  | "^" => some (.bxor,4)
  | "&" => some (.band,5)
  | "==" => some (.eq,6)
  | "!=" => some (.ne,6)
  | "<" => some (.lt,7)
  | ">" => some (.gt,7)
  | "<=" => some (.le,7)
  | ">=" => some (.ge,7)
  | "+" => some (.add,9)
  | "-" => some (.sub,9)
  | "*" => some (.mul,10)
  | _ => none

def shift (left : Bool) (v : Value) : Parser Value := do
  let some k := (← pop).toNat? | throw "expected literal shift"
  if k >= v.width || (bin (← peek)).any (fun p => p.2 > 5) then throw "invalid shift"
  if k == 0 then return {v with bound := none}
  if left then
    let c ← literal (2^k) v.width
    return ← mask (← emit (.binary .mul v.id c.id) v.width)
  let z ← literal 0 v.width
  let mut acc := z
  for i in [:v.width-k] do
    let a ← literal (2^(i+k)) v.width
    let b ← literal (2^i) v.width
    let part ← emit (.binary .band v.id a.id) v.width
    let absent ← emit (.binary .eq part.id z.id) 0
    let one ← emit (.select absent.id z.id b.id) v.width
    acc ← emit (.binary .bor acc.id one.id) v.width
  return acc

mutual
partial def block (depth : Nat) : Parser Value := do
  let outer := (← get).locals
  for _ in [:4096] do
    if (← get).tokens[1]? != some "=" then break
    let key ← ident
    if ((← get).locals.lookup key).isSome then throw "duplicate binding"
    need "="
    let x ← expr 1 depth
    newline
    modify fun s => {s with locals := (key,{x with bound := none}) :: s.locals}
  let x ← if (← get).kernel then do
      if ← accept "if" then
        if depth ≥ 48 then throw "kernel nesting limit exceeded"
        conditional (depth+1)
      else
        unless ← accept "return" do throw "unsupported kernel statement"
        expr 1 depth
    else expr 1 depth
  newline
  modify fun s => {s with locals := outer}
  return x

partial def conditional (depth : Nat) : Parser Value := do
    let c ← expr 1 depth
    unless c.width == 0 do throw "expected Boolean condition"
    newline
    let a ← block depth
    need "else"
    newline
    let b ← block depth
    need "end"
    let x ← emit (.select c.id a.id b.id) (← common a b)
    return {x with bound := (do return max (← a.bound) (← b.bound))}

partial def atom (depth : Nat) : Parser Value := do
  let tok ← pop
  match tok with
  | "(" =>
    let x ← expr 1 depth
    need ")"
    return x
  | "true" | "false" => emit (.boolean (tok == "true")) 0
  | "if" =>
    if (← get).kernel then throw "kernel if requires two returning branches"
    conditional depth
  | _ =>
    if let some n := tok.toNat? then
      if n >= 2^32 then throw "word literal overflow"
      return { (← literal n 32) with bound := some n }
    if reservedWidth tok then
      if (← get).kernel then throw "unsupported kernel cast"
      let .ok w := width tok | throw "invalid cast"
      need "("
      let x ← expr 1 depth
      need ")"
      if x.width == 0 then throw "cannot cast Bool"
      let y := Value.mk x.id w none
      if w < x.width then return ← mask y
      return y
    unless ← allowedName tok do throw ("unsupported scalar expression: " ++ tok)
    unless ← accept "(" do
      let some x := (← get).locals.lookup tok | throw ("unbound scalar: " ++ tok)
      return x
    let defs := (← get).defs
    let id := defs.findIdx (·.name == tok)
    let some d := defs[id]? | throw ("unknown method: " ++ tok)
    let mut args := #[]
    for (_,w) in d.args do
      if !args.isEmpty then need ","
      let v ← expr 1 depth
      unless permits v w do throw "argument type mismatch"
      args := args.push v.id
    need ")"
    emit (.call id args.toList) d.ret

partial def expr (prec depth : Nat) : Parser Value := do
  if depth >= 64 then throw "expression nesting limit exceeded"
  let kernel := (← get).kernel
  let mut x ← atom (depth+1)
  let mut compared := false
  for _ in [:4096] do
    let tok ← peek
    if kernel && (tok == "<<" || tok == ">>") then throw "unsupported kernel shift"
    if prec <= 5 && (tok == "<<" || tok == ">>") then
      discard pop
      x ← shift (tok == "<<") x
      continue
    let some (op,p) := (if kernel then kernelBin else bin) tok | break
    if p < prec then break
    if !kernel && p == 1 && compared then throw "chained comparison"
    compared := p == 1
    discard pop
    let y ← expr (p+1) (depth+1)
    let w ← common x y
    if (tok == "&&" || tok == "||") && w != 0 then throw "expected Boolean operands"
    let some t := op.result (storage w) | throw "invalid scalar operator"
    x ← emit (.binary op x.id y.id) (if t == .bit then 0 else w)
    if op == .add || op == .sub || op == .mul then x ← mask x
  return x
end

structure Method where
  name : String
  types : List Ty
  out : Ty
  body : Body

def elaborate (d : Decl) : Parser Method := do
  for (arg,i) in d.args.zipIdx do
    let x ← mask ⟨i,arg.2,none⟩
    modify fun s => {s with locals := (arg.1,x) :: s.locals}
  let result ← block 0
  need "end"
  lines
  unless (← get).tokens.isEmpty do throw "trailing source"
  unless permits result d.ret do throw "wrong return width"
  return ⟨d.name,d.args.map (fun arg => storage arg.2),storage d.ret,
    ⟨d.args.length,(← get).code.toList,result.id⟩⟩

structure LinkState where
  arity : Nat
  code : Array Inst := #[]
  memo : List ((Nat × List Nat) × Nat) := []
  fuel : Nat := 65536

abbrev Link := StateT LinkState R

def lookup (ids : Array Nat) (i : Nat) : Link Nat := do
  let some v := ids[i]? | throw "invalid reference"
  return v

partial def expand (defs : List Method) (m : Method) (args : List Nat)
    (path : List String) : Link Nat := do
  if path.contains m.name then throw "recursive scalar calls are unsupported"
  if path.length >= 128 then throw "call depth limit exceeded"
  let mut ids := args.toArray
  for inst in m.body.code do
    let s ← get
    if s.fuel == 0 then throw "expansion budget exceeded"
    modify fun t => {t with fuel := t.fuel-1}
    if let .call f xs := inst then
      let actual ← xs.mapM (lookup ids)
      let key := (f,actual)
      if let some v := s.memo.lookup key then
        ids := ids.push v
      else
        let some callee := defs[f]? | throw "unknown callee"
        let v ← expand defs callee actual (m.name :: path)
        modify fun t => {t with memo := (key,v) :: t.memo}
        ids := ids.push v
    else
      if s.code.size >= 4096 then throw "linked instruction limit exceeded"
      let mapped ← match inst with
        | .binary op a b => pure (Inst.binary op (← lookup ids a) (← lookup ids b))
        | .select c a b => pure (Inst.select (← lookup ids c) (← lookup ids a) (← lookup ids b))
        | _ => pure inst
      ids := ids.push (s.arity+s.code.size)
      modify fun t => {t with code := t.code.push mapped}
  lookup ids m.body.output

def link (defs : List Method) (m : Method) : R Method := do
  let n := m.types.length
  let (r,s) ← (expand defs m (List.range n) []).run {arity := n}
  return {m with body := ⟨n,s.code.toList,r⟩}

structure Book where
  defs : List Method
  laws : List Method

def readFile (role : Role) (src : String) : R (List Decl) := do
  (headers role).run' {tokens := ← tokenize src}

def read (sources contracts : List String) : R Book := do
  let mode := if contracts.isEmpty then Role.mixed else Role.source
  let impl ← sources.mapM (readFile mode)
  let spec ← contracts.mapM (readFile .contract)
  let ds := (impl ++ spec).flatten
  if ds.length > 1024 then throw "too many declarations"
  unless (ds.map Decl.name).eraseDups.length == ds.length do throw "duplicate declaration"
  let defs := ds.filter (!·.law)
  let laws := ds.filter (·.law)
  if defs.any (·.kernel) && (defs.any (!·.kernel) || (contracts.isEmpty && !laws.isEmpty)) then
    throw "kernels require a pure kernel unit and separate contracts"
  if defs.isEmpty then throw "no scalar definition"
  if !contracts.isEmpty && laws.isEmpty then throw "empty contract"
  let lower := fun (d : Decl) =>
    (elaborate d).run' {kernel := d.kernel, tokens := d.tokens, defs, arity := d.args.length}
  let methods ← defs.mapM lower
  let obligations ← laws.mapM lower
  return ⟨← methods.mapM (link methods), ← obligations.mapM (link methods)⟩

end Sator.VerifySource
