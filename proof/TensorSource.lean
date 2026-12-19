import TensorMemory

/-! Read the resolved data again without sharing the compiler's tokens,
    type checker, node numbers, use counts or memory layout. -/
namespace Sator.TensorSource
open Tensor TensorMemory

abbrev R := Except String

def nameChar (c : Char) : Bool := c.isAlphanum || c == '_'

def tokens (src : String) : R (List String) := do
  let cs := src.toList.toArray
  let mut out := #[]
  let mut i := 0
  for _ in [:cs.size] do
    if i >= cs.size then break
    let c := cs[i]!
    i := i+1
    if c == ' ' || c == '\t' then continue
    if c == '#' then
      for _ in [i:cs.size] do
        if cs[i]! == '\n' then break
        i := i+1
      continue
    if c == '\r' then
      unless cs[i]? == some '\n' do throw "bare CR in tensor source"
      continue
    if nameChar c then
      let start := i-1
      for _ in [i:cs.size] do
        if !nameChar cs[i]! then break
        i := i+1
      out := out.push (String.ofList (cs.extract start i).toList)
    else if "\n(),:=".toList.contains c then
      out := out.push (String.singleton c)
    else throw "invalid tensor token"
    if out.size > 1000000 then throw "tensor token limit exceeded"
  return out.toList

inductive Op where
  | param
  | matmul (a b : Nat)
  | zip (k : Binary) (a b : Nat)
  | relu (a : Nat)
  | trans (a : Nat)
  | reduce (rows : Bool) (a : Nat)
  deriving Inhabited

structure Node where
  shape : Shape
  op : Op

instance : Inhabited Node := ⟨⟨⟨0,0⟩, .param⟩⟩

structure Graph where
  name : String
  wide : Bool
  arity : Nat
  nodes : Array Node
  result : Nat

structure Reader where
  stream : List String
  nodes : Array Node := #[]
  locals : Std.HashMap String Nat := {}

abbrev Parser := StateT Reader R

def peek : Parser String := return (← get).stream.headD ""

def pop : Parser String := do
  let r ← get
  let t :: rest := r.stream | throw "unexpected end of tensor method"
  set {r with stream := rest}
  return t

def take (s : String) : Parser Bool := do
  if (← peek) != s then return false
  discard pop
  return true

def need (s : String) : Parser Unit := do
  unless ← take s do throw ("expected " ++ s)

def lines : Parser Unit :=
  modify fun r => {r with stream := r.stream.dropWhile (· == "\n")}

def eol : Parser Unit := do
  need "\n"
  lines

def ident : Parser String := do
  let key ← pop
  unless key.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    key.toList.all nameChar &&
    !["def","law","extern","if","else","end","true","false","U32","Bool"].contains key do
    throw "expected tensor identifier"
  return key

def dimension : Parser Nat := do
  need ","
  let digits := (← pop).toList.dropWhile (· == '0')
  if digits.isEmpty || digits.length > 8 || !digits.all Char.isDigit then throw "invalid dimension"
  let some n := (String.ofList digits).toNat? | throw "invalid decimal"
  return n

def annotation : Parser (Bool × Shape) := do
  need ":"
  need "Tensor"
  need "("
  let tag ← pop
  unless tag == "F32" || tag == "F64" do throw "expected F32 or F64"
  let s : Shape := ⟨← dimension, ← dimension⟩
  need ")"
  unless decide (Valid s) do throw "invalid tensor shape"
  return (tag == "F64", s)

def bindName (name : String) (i : Nat) : Parser Unit := do
  if (← get).locals.contains name then throw "duplicate tensor binding"
  modify fun r => {r with locals := r.locals.insert name i}

def emit (s : Shape) (op : Op) : Parser Nat := do
  let index := (← get).nodes.size
  modify fun r => {r with nodes := r.nodes.push ⟨s,op⟩}
  return index

def shape (i : Nat) : Parser Shape := do
  let some x := (← get).nodes[i]? | throw "invalid tensor source"
  return x.shape

def expr : Nat → Parser Nat
  | 0 => throw "tensor expression too deep"
  | fuel + 1 => do
    let key ← ident
    unless ← take "(" do
      let some i := (← get).locals[key]? | throw "unknown tensor"
      return i
    let x ← expr fuel
    let a ← shape x
    let (s, op) ← match key with
      | "relu" => pure (a, Op.relu x)
      | "transpose" => pure (⟨a.cols,a.rows⟩, .trans x)
      | "sum_rows" => pure (⟨1,a.cols⟩, .reduce true x)
      | "sum_cols" => pure (⟨a.rows,1⟩, .reduce false x)
      | "matmul" | "add" | "sub" | "mul" => do
        need ","
        let y ← expr fuel
        let b ← shape y
        if key == "matmul" then
          let some t := matmul a b | throw "invalid tensor product"
          pure (t, .matmul x y)
        else
          let some t := broadcast a b | throw "invalid broadcast"
          let k : Binary := if key == "add" then .add else if key == "sub" then .sub else .mul
          pure (t, .zip k x y)
      | _ => throw "unknown tensor operation"
    need ")"
    emit s op

def method : Parser Graph := do
  modify fun r => {r with nodes := #[], locals := {}}
  need "def"
  let key ← ident
  need "("
  let mut wide := false
  for i in [:(← get).stream.length] do
    let x ← ident
    let (w, s) ← annotation
    if i > 0 && w != wide then throw "mixed tensor precisions"
    wide := w
    bindName x (← emit s .param)
    if ← take ")" then break
    need ","
  let arity := (← get).nodes.size
  let (w, ret) ← annotation
  if arity == 0 || w != wide then throw "invalid tensor signature"
  eol
  for _ in [:(← get).stream.length] do
    if (← get).stream[1]? != some "=" then break
    let k ← ident
    need "="
    bindName k (← expr 64)
    eol
  let result ← expr 64
  unless decide ((← shape result) = ret) do throw "wrong result shape"
  eol
  need "end"
  if (← peek) != "" then eol
  return ⟨key,wide,arity,(← get).nodes,result⟩

def file : Parser (Array Graph) := do
  let mut gs := #[]
  lines
  for _ in [:(← get).stream.length] do
    if (← peek) == "" then break
    gs := gs.push (← method)
  return gs

def operands : Op → List Nat
  | .param => []
  | .relu a | .trans a | .reduce _ a => [a]
  | .matmul a b | .zip _ a b => [a,b]

structure Producer where
  dest : Nat
  op : Op
  bias : Option Nat := none
  active : Bool := false

/-- Propagate demand through the unfused graph first. A dead consumer
    cannot prevent contraction of a private product. -/
def used (g : Graph) : Array Nat := Id.run do
  let mut refs := (Array.replicate g.nodes.size 0).set! g.result 1
  for d in [0:g.nodes.size - g.arity] do
    let i := g.nodes.size - 1 - d
    if refs[i]! > 0 then
      for k in operands g.nodes[i]!.op do
        let n := refs[k]!
        refs := refs.set! k (n+1)
  return refs

def schedule (g : Graph) : List Producer := Id.run do
  let mut refs := used g
  let mut out := []
  for d in [0:g.nodes.size - g.arity] do
    let i := g.nodes.size - 1 - d
    if refs[i]! == 0 then continue
    let original := g.nodes[i]!.op
    let mut product := i
    let mut bias := none
    if let .relu a := original then
      if g.arity ≤ a && refs[a]! == 1 then product := a
    let activated := product != i
    if let .zip .add a b := g.nodes[product]!.op then
      if g.arity ≤ a && refs[a]! == 1 &&
          decide (g.nodes[a]!.shape = g.nodes[product]!.shape) then
        bias := some b
        product := a
    if let .matmul a b := g.nodes[product]!.op then
      refs := refs.set! product 0
      if let .relu x := original then refs := refs.set! x 0
      out := ⟨i,.matmul a b,bias,activated⟩ :: out
    else
      out := {dest := i, op := original} :: out
  return out

def operation (blocks : Array (Option Block)) (s : Producer) : R Action := do
  let lookup := fun i : Nat => do
    let some (some b) := blocks[i]? | throw "unavailable tensor source"
    pure b
  match s.op with
  | .param => throw "unexpected input in schedule"
  | .relu a => return .relu (← lookup a)
  | .trans a => return .trans (← lookup a)
  | .reduce true a => return .rows (← lookup a)
  | .reduce false a => return .cols (← lookup a)
  | .zip k a b => return .zip k (← lookup a) (← lookup b)
  | .matmul a b =>
    let c ← s.bias.mapM lookup
    return .gemm (← lookup a) (← lookup b) c s.active

def layout (g : Graph) : R Plan := do
  if g.arity > 4096 then throw "tensor input limit"
  let mut storage : Array (Option Block) := Array.replicate g.nodes.size none
  let mut pos := 0
  let mut inputs := #[]
  for i in [:g.arity] do
    let b : Block := ⟨pos,g.nodes[i]!.shape⟩
    inputs := inputs.push b
    pos := b.stop
    storage := storage.set! i (some b)
  if g.result < g.arity then
    let x := inputs[g.result]!
    return ⟨g.wide,inputs.toList,[⟨⟨pos,x.dims⟩,.copy x⟩]⟩
  let mut tape := #[]
  for step in schedule g do
    let dst : Block := ⟨pos,g.nodes[step.dest]!.shape⟩
    let action ← operation storage step
    tape := tape.push (Step.mk dst action)
    pos := dst.stop
    storage := storage.set! step.dest (some dst)
    if tape.size > 4096 then throw "tensor stage limit"
  return ⟨g.wide,inputs.toList,tape.toList⟩

def read (sources : List String) (entry : String) : R Plan := do
  let mut found := none
  let mut names : Std.HashSet String := {}
  let mut budget := 1000000
  let mut bytes := 16777216
  for src in sources do
    if bytes < src.utf8ByteSize then throw "tensor source size limit"
    bytes := bytes - src.utf8ByteSize
    let ts ← tokens src
    if budget < ts.length then throw "tensor token limit"
    budget := budget - ts.length
    let (graphs, state) ← file.run {stream := ts}
    unless state.stream.isEmpty do throw "leftover source"
    for graph in graphs do
      if names.contains graph.name then throw "duplicate method"
      names := names.insert graph.name
      if graph.name == entry then found := some graph
  let some g := found | throw "missing tensor method"
  layout g

def replay (sources : List String) (entry : String) (p : Plan) : Bool :=
  match read sources entry with
  | .error _ => false
  | .ok next => decide (p = next) && check p

theorem replay_sound {sources : List String} {entry : String} {p : Plan}
    (good : replay sources entry p) :
    read sources entry = .ok p ∧ Certified p := by
  unfold replay at good
  split at good
  · contradiction
  · rename_i q same
    obtain ⟨eq,test⟩ := Bool.and_eq_true_iff.mp good
    rw [of_decide_eq_true eq] at *
    exact ⟨same, sound test⟩

end Sator.TensorSource

#print axioms Sator.TensorSource.replay_sound
