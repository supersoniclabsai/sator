import FloatWasm

/-! A closed Wasm machine for OPERA's returning kernels. Its decoder
    consumes the supplied bytes, including the function signatures and
    export table. It does not take an AST, compiler schedule or branch
    trace as input. Run it only after the canonical image check: this is
    a bounded execution model, not a general Wasm validator. -/
namespace Sator.FloatSource.Machine
open WasmBytes Binary64

-- Restrict even malformed inputs to five LEB bytes per immediate.
def unsigned (xs : Data) : Option (Nat × Data) := do
  let (n,_) ← readU (xs.take 5)
  guard (n < 2^32)
  return (n, ← consume (uint n) xs)

def signed (xs : Data) : Option (BitVec 32 × Data) := do
  let (n,_) ← readS (xs.take 5)
  let w := BitVec.ofInt 32 n
  return (w, ← consume (sint w) xs)

def sized (xs : Data) : Option (Data × Data) := do
  let (n,rest) ← unsigned xs
  let part := rest.take n
  guard (part.length == n)
  return (part,rest.drop n)

def sectionData (id : Nat) (xs : Data) : Option (Data × Data) := do
  sized (← consume [id] xs)

inductive Value where
  | word (n : BitVec 32)
  | wide (n : Bits)
  | double (n : Bits)
  deriving DecidableEq, Repr

def Value.ty : Value → Nat
  | .word _ => 0x7f
  | .wide _ => 0x7e
  | .double _ => 0x7c

def zeroOf : Nat → Option Value
  | 0x7f => some (.word 0)
  | 0x7c => some (.double 0)
  | _ => none

inductive Ins where
  | literal (v : Value)
  | read (i : Nat)
  | write (i : Nat)
  | call (i : Nat)
  | branch (tag : Nat) (yes no : List Ins)
  | op (code : Nat)

-- Only the literal shift distance 32 is used with i64.const.
def instruction (code : Nat) (xs : Data) : Option (Ins × Data) := do
  match code with
  | 0x10 | 0x20 | 0x21 =>
    let (n,ys) ← unsigned xs
    return (if code == 0x10 then .call n else if code == 0x20 then .read n else .write n,ys)
  | 0x41 =>
    let (n,ys) ← signed xs
    return (.literal (.word n),ys)
  | 0x42 => return (.literal (.wide 32), ← consume [32] xs)
  | 0x44 =>
    let octets := xs.take 8
    guard (octets.length == 8)
    let n := octets.foldr (fun b high => b + 256 * high) 0
    return (.literal (.double (bits n)),xs.drop 8)
  | 0xfc => return (.op 0xfc03, ← consume [3] xs)
  | 0x00 | 0x1b | 0x45 | 0x46 | 0x47 | 0x49 | 0x4b | 0x4d | 0x4f
  | 0x61 | 0x62 | 0x63 | 0x64 | 0x65 | 0x66 | 0x6a | 0x6b | 0x6c
  | 0x6e | 0x70 | 0x71 | 0x72 | 0x73 | 0x74 | 0x76 | 0x84 | 0x86 | 0x88 | 0x99
  | 0x9a | 0x9f | 0xa0 | 0xa1 | 0xa2 | 0xa3 | 0xa7 | 0xad | 0xb8
  | 0xbd | 0xbf => return (.op code,xs)
  | _ => none

-- Return the terminator separately so an unmatched else cannot be
-- consumed by an enclosing block. Both arms must decode.
def decodeBlock : Nat → Data → Option (List Ins × Nat × Data)
  | 0, _ => none
  | depth+1, data => do
    let mut xs := data
    let mut ops := []
    for _ in [:data.length] do
      let op::tail := xs | none
      if op == 0x0b || op == 5 then return (ops.reverse,op,tail)
      if op == 4 then
        let tag::ys := tail | none
        guard (tag == 0x40 || tag == 0x7c || tag == 0x7f)
        let (yes,stop,rest) ← decodeBlock depth ys
        if stop == 5 then
          let (no,last,more) ← decodeBlock depth rest
          guard (last == 0x0b)
          ops := .branch tag yes no :: ops
          xs := more
        else
          guard (tag == 0x40)
          ops := .branch tag yes [] :: ops
          xs := rest
      else
        let (ins,rest) ← instruction op tail
        ops := ins :: ops
        xs := rest
    none

structure Func where
  args : Data
  ret : Nat
  locals : List Value
  instructions : List Ins

structure Module where
  functions : Array Func
  entry : Nat

def decodeModule (name : String) (file : Data) : Option Module := do
  guard (file.length ≤ 1048576 && file.all (· < 256))
  let (types,xs) ← sectionData 1 (← consume header file)
  let (funcs,xs) ← sectionData 3 xs
  let (exports,xs) ← sectionData 7 xs
  let (code,tail) ← sectionData 10 xs
  guard tail.isEmpty
  let (count,types) ← unsigned types
  guard (count > 0 && count ≤ 8192)
  let funcs ← consume (uint count) funcs
  let code ← consume (uint count) code
  let (label,rest) ← sized (← consume [1] exports)
  guard (label == name.toUTF8.data.toList.map UInt8.toNat)
  let (entry,rest) ← unsigned (← consume [0] rest)
  guard (entry < count && rest.isEmpty)
  let mut ts := types
  let mut ids := funcs
  let mut bodies := code
  let mut fs := #[]
  for i in [:count] do
    let (args,rest) ← sized (← consume [0x60] ts)
    guard (args.length ≤ 1000 && args.all (fun t => (zeroOf t).isSome))
    let 1::ret::more := rest | none
    guard (zeroOf ret).isSome
    ts := more
    ids ← consume (uint i) ids
    let (body,next) ← sized bodies
    bodies := next
    let (n,rest) ← unsigned body
    guard (args.length + n ≤ 50000)
    let mut localBytes := rest
    let mut locals := []
    for _ in [:n] do
      let 1::tag::bytes := localBytes | none
      locals := (← zeroOf tag) :: locals
      localBytes := bytes
    let (ops,stop,ending) ← decodeBlock 256 localBytes
    guard (stop == 11 && ending.isEmpty)
    fs := fs.push (Func.mk args ret locals.reverse ops)
  guard (ts.isEmpty && ids.isEmpty && bodies.isEmpty)
  return ⟨fs,entry⟩


abbrev Stack := List Value

def flag (b : Bool) : Value := .word (if b then 1 else 0)

def unary : Nat → Value → Option Value
  | 0x45, .word n => some (flag (n == 0))
  | 0x99, .double n => some (.double (Soft64.abs n))
  | 0x9a, .double n => some (.double (Soft64.neg n))
  | 0x9f, .double n => some (.double (Soft64.sqrt n))
  | 0xa7, .wide n => some (.word (n.setWidth 32))
  | 0xad, .word n => some (.wide (n.setWidth 64))
  | 0xb8, .word n => some (.double (Soft64.ofWord n.toNat))
  | 0xbd, .double n => some (.wide n)
  | 0xbf, .wide n => some (.double n)
  | 0xfc03, .double n => some (.word (BitVec.ofNat 32 (Soft64.toWord n)))
  | _, _ => none

def binary : Nat → Value → Value → Option Value
  | op, .word a, .word b =>
    match op with
    | 0x46 => some (flag (a == b))
    | 0x47 => some (flag (a != b))
    | 0x49 => some (flag (a < b))
    | 0x4b => some (flag (a > b))
    | 0x4d => some (flag (a ≤ b))
    | 0x4f => some (flag (a ≥ b))
    | 0x6a => some (.word (a + b))
    | 0x6b => some (.word (a - b))
    | 0x6c => some (.word (a * b))
    | 0x6e => if b == 0 then none else some (.word (a / b))
    | 0x70 => if b == 0 then none else some (.word (a % b))
    | 0x71 => some (.word (a &&& b))
    | 0x72 => some (.word (a ||| b))
    | 0x73 => some (.word (a ^^^ b))
    | 0x74 => some (.word (a <<< (b.toNat % 32)))
    | 0x76 => some (.word (a >>> (b.toNat % 32)))
    | _ => none
  | op, .wide a, .wide b =>
    match op with
    | 0x84 => some (.wide (a ||| b))
    | 0x86 => some (.wide (a <<< (b.toNat % 64)))
    | 0x88 => some (.wide (a >>> (b.toNat % 64)))
    | _ => none
  | op, .double a, .double b =>
    match op with
    | 0x61 => some (flag (Soft64.equal a b))
    | 0x62 => some (flag (!Soft64.equal a b))
    | 0x63 => some (flag (Soft64.less a b))
    | 0x64 => some (flag (Soft64.less b a))
    | 0x65 => some (flag (Soft64.less a b || Soft64.equal a b))
    | 0x66 => some (flag (Soft64.less b a || Soft64.equal a b))
    | 0xa0 => some (.double (Soft64.add a b))
    | 0xa1 => some (.double (Soft64.sub a b))
    | 0xa2 => some (.double (Soft64.mul a b))
    | 0xa3 => some (.double (Soft64.div a b))
    | _ => none
  | _, _, _ => none

def operate (op : Nat) (stack : Stack) : Option Stack := do
  let y::tail := stack | none
  if op == 0x1b then
    let .word cond := y | none
    let right::left::rest := tail | none
    guard (left.ty == right.ty)
    return (if cond == 0 then right else left) :: rest
  if let some x := unary op y then return x :: tail
  let x::rest := tail | none
  return (← binary op x y) :: rest

def resultShape (tag : Nat) (stack : Stack) : Bool :=
  match stack with
  | [] => tag == 0x40
  | [v] => tag == v.ty
  | _ => false

-- Each branch and call has its own operand stack. A branch shares locals
-- with its parent. A call receives a fresh activation and its own locals.
-- The remaining instruction budget passes through both kinds of control.
def executeFrom (fs : Array Func) : Nat → Stack → Nat → Array Value → List Ins →
    Option (Nat × Array Value × Stack)
  | 0, _, _, _, _ => none
  | depth+1, operands, budget, initial, ops => do
    let mut fuel := budget
    let mut locals := initial
    let mut stack := operands
    for ins in ops do
      guard (fuel > 0)
      fuel := fuel - 1
      match ins with
      | .literal n => stack := n :: stack
      | .read i => stack := (← locals[i]?) :: stack
      | .write i =>
        let x::rest := stack | none
        guard ((← locals[i]?).ty == x.ty)
        locals := locals.setIfInBounds i x
        stack := rest
      | .op op => stack ← operate op stack
      | .branch tag yes no =>
        let .word cond::rest := stack | none
        let (left,ls,values) ← executeFrom fs depth [] fuel locals (if cond == 0 then no else yes)
        guard (resultShape tag values)
        fuel := left
        locals := ls
        stack := values ++ rest
      | .call i =>
        let f ← fs[i]?
        let args := (stack.take f.args.length).reverse
        guard (args.map Value.ty == f.args)
        let (left,_,values) ← executeFrom fs depth [] fuel (args ++ f.locals).toArray f.instructions
        guard (resultShape f.ret values)
        fuel := left
        stack := values ++ stack.drop f.args.length
    return (fuel,locals,stack)

def execute (fs : Array Func) (depth : Nat) := executeFrom fs depth []

def input (tag n : Nat) : Option Value := do
  match tag with
  | 0x7f =>
    guard (n < 2^32)
    return .word (BitVec.ofNat 32 n)
  | 0x7c =>
    guard (n < 2^64)
    return .double (bits n)
  | _ => none

def runModule (file : Data) (name : String) (args : List Nat) : Option Value := do
  let m ← decodeModule name file
  let f ← m.functions[m.entry]?
  guard (args.length == f.args.length)
  let vs ← (f.args.zip args).mapM (fun (t,n) => input t n)
  let (_,_,[v]) ← execute m.functions 512 2000000 (vs ++ f.locals).toArray f.instructions | none
  guard (v.ty == f.ret)
  return v

def expected (c : Candidate) : Value :=
  if c.entry.decl.ret == 64 then .double (observe (bits c.value))
  else .word (BitVec.ofNat 32 c.value)

def agrees (c : Candidate) (file : Data) : Bool :=
  runModule file c.entry.decl.name c.args == some (expected c)

def reported (w : Nat) (s : String) : Option Value := do
  let n ← parseValue w s
  if w == 64 then return .double (observe (bits n))
  return .word (BitVec.ofNat 32 n)

/-- The VM reads the supplied bytes, independently of the source evaluator.
    Both the exact emitted program and the result on this input must match. -/
theorem run_sound {r : Request} {c : Candidate} {out : String} {file : Data}
    (source : Web.Direct r c out file) (vm : agrees c file) :
    read r.sources r.contracts = .ok c.program ∧
    arguments c.entry r.inputs = some c.args ∧
    Web.image c.program r.name c.id = some file ∧
    applyMethod c.program.defs c.entry c.args = .ok c.value ∧
    runModule file r.name c.args = some (expected c) ∧
    reported c.entry.decl.ret out = some (expected c) ∧
    ∀ l ∈ c.program.laws, l.decl.args.map Prod.snd = c.entry.decl.args.map Prod.snd ∧
      applyMethod c.program.defs l c.args = .ok 1 := by
  obtain ⟨src,_,name,args,image,value,actual,laws⟩ := Web.direct_sound source
  unfold agrees at vm
  rw [name] at vm
  refine ⟨src,args,image,value,eq_of_beq vm,?_,laws⟩
  cases h : parseValue c.entry.decl.ret out with
  | none => simp [h] at actual
  | some n =>
    rw [h,Option.map_some,Option.some.injEq] at actual
    unfold reported
    rw [h]
    by_cases fp : c.entry.decl.ret = 64
    · simp [observable,fp] at actual
      have same := BitVec.eq_of_toNat_eq actual
      simp [expected,fp,same]
    · simp [observable,fp] at actual
      simp [expected,fp,actual]

theorem bundle_direct {runtime : String} {r : Request} {d : Bundle} {c : Candidate}
    {out : String} {file : Data}
    (bundle : Accepted runtime r d c out) (bytes : Web.checkBytes c file) :
    Web.Direct r c out file := by
  obtain ⟨origin,bound,seen⟩ := bundle
  simp only [gate,binding,Bool.and_eq_true,beq_iff_eq] at bound
  exact ⟨origin,bound.1.1.1.2,bound.2,seen,bytes⟩

end Sator.FloatSource.Machine

#print axioms Sator.FloatSource.Machine.run_sound
#print axioms Sator.FloatSource.Machine.bundle_direct
