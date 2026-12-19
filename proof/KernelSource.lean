import FloatSource

/-! An independent reader for the mutable kernel subset used by OPERA.
    Infer locals from their first assignment, keep block scopes separate,
    and check loans in argument evaluation order. No compiler input other
    than the original source is used to construct these instructions. -/
namespace Sator.KernelSource
abbrev R := Except String

inductive Ty where
  | word | bit | shared | exclusive | owned | unit
  deriving BEq, Inhabited

def Ty.scalar (t : Ty) := t == .word || t == .bit

structure Decl where
  name : String
  params : List (String × Ty)
  result : Ty
  body : List String
  deriving Inhabited

open VerifySource in
def annotationType : VerifySource.Parser Ty := do
  need ":"
  match ← pop with
  | "U32" => return .word
  | "Bool" => return .bit
  | "Unit" => return .unit
  | t =>
    unless t == "Array" || t == "Mut" do throw "unsupported kernel type"
    need "("
    need "U32"
    need ")"
    return if t == "Array" then .shared else .exclusive

open VerifySource in
def headers : VerifySource.Parser (List KernelSource.Decl) := do
  lines
  let mut ds : Array KernelSource.Decl := #[]
  for _ in [:256] do
    if (← peek).isEmpty then break
    need "kernel"
    need "def"
    let name ← ident
    if ds.any (·.name == name) then throw "duplicate kernel"
    need "("
    let mut params := #[]
    for i in [:64] do
      if (← peek) == ")" then break
      if i != 0 then need ","
      let arg ← ident
      let t ← annotationType
      if t == Ty.unit then throw "Unit argument"
      params := params.push (arg,t)
    need ")"
    let ret ← annotationType
    if ret == Ty.exclusive then throw "borrowed return"
    newline
    let (body,rest) := (← get).tokens.span (· != "kernel")
    modify fun s => {s with tokens := rest}
    ds := ds.push ⟨name,params.toList,if ret == Ty.shared then Ty.owned else ret,body⟩
  unless (← peek).isEmpty do throw "kernel count limit"
  return ds.toList

def read (src : String) : R (List Decl) := do
  let ts ← VerifySource.tokenizeMode (src ++ "\n") false true
  headers.run' {tokens := ts, kernel := true}

inductive Inst where
  | const (n : Nat)
  | get (id : Nat)
  | set (id : Nat)
  | call (id : Nat)
  | alu (op : Core.Op)
  | div | rem | shl | shr | eqz
  | load | store | address | alloc
  | cond (value : Bool)
  | otherwise | finish | loopStart | exitIf | repeatLoop | drop | ret

abbrev Code := List Inst
structure Expr where
  ty : Ty
  code : Code

structure Binding where
  name : String
  id : Nat
  ty : Ty
  counter : Bool

structure State where
  tokens : List String
  book : List Decl
  result : Ty
  scope : List Binding := []
  loans : List (Nat × Bool) := []
  nextId : Nat := 0

abbrev P := StateT State R

def look : P String := return (← get).tokens.headD ""
def takeToken : P String := do
  let s ← get
  let t::ts := s.tokens | throw "unexpected end of kernel"
  set {s with tokens := ts}
  return t

def expect (token : String) : P Unit := do
  let t ← takeToken
  unless t == token do throw s!"expected '{token}', got '{t}'"

def newline : P Unit := do
  expect "\n"
  modify fun s => {s with tokens := s.tokens.dropWhile (· == "\n")}

def nameOK (s : String) : Bool :=
  match (VerifySource.allowedName s).run' {tokens := [], kernel := true} with
  | .ok b => b
  | .error _ => false

def find (name : String) : P (Option Binding) :=
  return (← get).scope.find? (·.name == name)

def bound (name : String) : P Binding := do
  let some b ← find name | throw ("unbound variable " ++ name)
  return b

def declare (name : String) (ty : Ty) (counter := false) : P Nat := do
  let s ← get
  if !nameOK name || (← find name).isSome then throw ("invalid binding " ++ name)
  if s.nextId ≥ 8192 || s.scope.length ≥ 1024 then throw "local limit"
  set {s with scope := ⟨name,s.nextId,ty,counter⟩ :: s.scope, nextId := s.nextId+1}
  return s.nextId

def borrow (b : Binding) (write : Bool) : P Unit := do
  unless b.ty == .owned || b.ty == .exclusive || (!write && b.ty == .shared) do
    throw "invalid array access"
  let s ← get
  if s.loans.any (fun (id,w) => id == b.id && (write || w)) then throw "overlapping borrow"
  set {s with loans := (b.id,write) :: s.loans}

def scopedLoans {α : Type} (act : P α) : P α := do
  let saved := (← get).loans
  let a ← act
  modify fun s => {s with loans := saved}
  return a

def require (t : Ty) (e : Expr) : P Code := do
  unless e.ty == t do throw "kernel type mismatch"
  return e.code

def precedence (x : String) : Option Nat :=
  if x == "<<" || x == ">>" then some 8 else FloatSource.precedence x

def combine (x : Expr) (op : String) (y : Expr) : P Expr := do
  if !x.ty.scalar || x.ty != y.ty then throw "incompatible operands"
  if op == "&&" || op == "||" then
    unless x.ty == .bit do throw "expected Bool"
    let (yes,no) := if op == "&&" then (y.code,[Inst.const 0]) else ([Inst.const 1],y.code)
    return ⟨.bit,x.code ++ [.cond true] ++ yes ++ [.otherwise] ++ no ++ [.finish]⟩
  if let some (alu,_) := VerifySource.kernelBin op then
    let some ty := alu.result (if x.ty == .word then .word else .bit) | throw "bad operand type"
    return ⟨if ty == .word then .word else .bit,x.code ++ y.code ++ [.alu alu]⟩
  unless x.ty == .word do throw "expected U32"
  let inst ← match op with
    | "<<" => pure Inst.shl
    | ">>" => pure Inst.shr
    | "/" => pure Inst.div
    | "%" => pure Inst.rem
    | _ => throw "unsupported operator"
  return ⟨.word,x.code ++ y.code ++ [inst]⟩

abbrev SubExpr := Nat → P Expr

def call (sub : SubExpr) (name : String) : P Expr := scopedLoans do
  let some (fn,id) := (← get).book.zipIdx.find? (·.1.name == name)
    | throw ("unknown function " ++ name)
  expect "("
  let mut code : Code := []
  for ((_,t),i) in fn.params.zipIdx do
    if i != 0 then expect ","
    if t.scalar then
      code := code ++ (← require t (← sub 1))
    else
      let b ← bound (← takeToken)
      borrow b (t == .exclusive)
      code := code ++ [.get b.id]
  expect ")"
  return ⟨fn.result,code ++ [.call id]⟩

def address (sub : SubExpr) (b : Binding) : P Code := scopedLoans do
  borrow b false
  expect "["
  let idx ← require .word (← sub 1)
  expect "]"
  return [.get b.id] ++ idx ++ [.address]

def atom (sub : SubExpr) : P Expr := do
  let t ← takeToken
  if let some n := FloatSource.wordLiteral t then return ⟨.word,[.const n]⟩
  match t with
  | "true" | "false" => return ⟨.bit,[.const (if t == "true" then 1 else 0)]⟩
  | "(" =>
    let x ← sub 1
    expect ")"
    return x
  | "!" => return ⟨.bit,(← require .bit (← sub 11)) ++ [.eqz]⟩
  | "-" => return ⟨.word,[.const 0] ++ (← require .word (← sub 11)) ++ [.alu .sub]⟩
  | "~" => return ⟨.word,(← require .word (← sub 11)) ++ [.const 0xffffffff,.alu .bxor]⟩
  | "buffer" =>
    expect "("
    let n ← require .word (← sub 1)
    expect ","
    let v ← require .word (← sub 1)
    expect ")"
    return ⟨.owned,n ++ v ++ [.alloc]⟩
  | "len" =>
    expect "("
    let b ← bound (← takeToken)
    scopedLoans (borrow b false)
    expect ")"
    return ⟨.word,[.get b.id,.load]⟩
  | "select" =>
    expect "("
    let test ← require .bit (← sub 1)
    expect ","
    let yes ← sub 1
    unless yes.ty.scalar do throw "non-scalar select"
    expect ","
    let no ← require yes.ty (← sub 1)
    expect ")"
    return ⟨yes.ty,test ++ [.cond true] ++ yes.code ++ [.otherwise] ++ no ++ [.finish]⟩
  | _ =>
    if (← look) == "(" then return ← call sub t
    let b ← bound t
    if b.ty.scalar then return ⟨b.ty,[.get b.id]⟩
    return ⟨.word,(← address sub b) ++ [.load]⟩

def expr : Nat → SubExpr
  | 0, _ => throw "expression depth limit"
  | fuel+1, floor => do
    let mut x ← atom (expr fuel)
    for _ in [:100000] do
      let op ← look
      let some prec := precedence op | break
      if prec < floor then break
      discard takeToken
      x ← combine x op (← expr fuel (prec+1))
    return x

def assign (name : String) : P Code := do
  unless nameOK name do throw ("invalid statement " ++ name)
  if (← look) == "(" then
    let x ← call (expr 47) name
    return if x.ty == .unit then x.code else x.code ++ [.drop]
  if (← look) == "[" then
    let b ← bound name
    if b.ty != .owned && b.ty != .exclusive then throw "write to immutable array"
    let dst ← address (expr 48) b
    expect "="
    return dst ++ (← require .word (← expr 48 1)) ++ [.store]
  expect "="
  let x ← expr 48 1
  if x.ty == .unit then throw "Unit binding"
  let id ← match ← find name with
    | none => declare name x.ty
    | some b => do
      if b.counter || b.ty != x.ty then throw "invalid reassignment"
      pure b.id
  return x.code ++ [.set id]

def returnCode : P Code := do
  let ty := (← get).result
  if ty == .unit then return [.ret]
  if ty == .owned then
    if let name :: "\n" :: _ := (← get).tokens then
      let b ← bound name
      unless b.ty == .owned do throw "return of borrowed buffer"
      discard takeToken
      return [.get b.id,.ret]
  return (← require ty (← expr 48 1)) ++ [.ret]

abbrev Block := P (Code × Bool)

def loopCode (block : Block) (counted : Bool) : P Code := do
  let saved := (← get).scope
  let mut setup : Code := []
  let mut test : Code := []
  let mut step : Code := []
  if counted then
    let name ← takeToken
    expect "in"
    let lo ← require .word (← expr 48 1)
    expect "..."
    let hi ← require .word (← expr 48 1)
    let id ← declare name .word true
    modify fun s => {s with nextId := s.nextId+1}
    setup := lo ++ [.set id] ++ hi ++ [.set (id+1)]
    test := [.get id,.get (id+1),.alu .ge]
    step := [.get id,.const 1,.alu .add,.set id]
  else
    test := (← require .bit (← expr 48 1)) ++ [.eqz]
  newline
  let (body,_) ← block
  expect "end"
  modify fun s => {s with scope := saved}
  return setup ++ [.loopStart] ++ test ++ [.exitIf] ++ body ++ step ++ [.repeatLoop]

def statement (nested : Block) : Block := do
  match ← takeToken with
  | "return" => return (← returnCode,true)
  | "if" =>
    let test ← require .bit (← expr 48 1)
    newline
    let (yes,a) ← nested
    let mut other : Code := []
    let mut exits := false
    if (← look) == "else" then
      discard takeToken
      newline
      let (no,b) ← nested
      other := .otherwise :: no
      exits := a && b
    expect "end"
    return (test ++ [.cond false] ++ yes ++ other ++ [.finish],exits)
  | "for" => return (← loopCode nested true,false)
  | "while" => return (← loopCode nested false,false)
  | name => return (← assign name,false)

def statements : Nat → Block
  | 0 => throw "statement depth limit"
  | fuel+1 => do
    let saved := (← get).scope
    let mut code := #[]
    let mut exits := false
    for _ in [:100000] do
      let t ← look
      if t == "end" || t == "else" then break
      if exits then throw "unreachable statement"
      let (ops,done) ← statement (statements fuel)
      code := code ++ ops.toArray
      exits := done
      newline
    modify fun s => {s with scope := saved}
    return (code.toList,exits)

structure Method where
  params : List Ty
  result : Ty
  locals : Nat
  code : Code

def method (d : Decl) : P Method := do
  for (name,ty) in d.params do discard (declare name ty)
  let (code,exits) ← statements 48
  expect "end"
  newline
  unless (← get).tokens.isEmpty do throw "unexpected trailing source"
  if d.result != .unit && !exits then throw "missing return"
  return ⟨d.params.map Prod.snd,d.result,(← get).nextId - d.params.length,code⟩

def lower (book : List Decl) (d : Decl) : R Method :=
  match (method d).run' {tokens := d.body,book,result := d.result} with
  | .ok m => .ok m
  | .error e => .error (d.name ++ ": " ++ e)

end Sator.KernelSource
