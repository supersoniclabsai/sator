import FloatMachine

/-! Binary64 batch PTX. Reconstruct a register schedule from the closed
    Wasm intermediate. Both the printer and the lane evaluator consume
    the same schedule. No producer-provided opcodes or labels are trusted. -/
namespace Sator.FloatSource.Gpu
open WasmBytes Binary64

-- A stack slot holds raw binary64 bits or a zero-extended unsigned word.
-- Reinterpretation and i32-to-i64 extension need no instruction.
inductive Alu where
  | trap | choose | identity | eqz | abs | neg | sqrt | narrow | widen | truncate
  | eq | ne | lt | gt | le | ge | feq | fne | flt | fgt | fle | fge
  | add | sub | mul | div | rem | band | bor | bxor | shl32 | shr32 | merge | shl | shr
  | fadd | fsub | fmul | fdiv

def decodeOp : Nat → Option Alu
  | 0 => some .trap | 0x1b => some .choose | 0x45 => some .eqz
  | 0x99 => some .abs | 0x9a => some .neg | 0x9f => some .sqrt
  | 0xa7 => some .narrow | 0xb8 => some .widen | 0xfc03 => some .truncate
  | 0xad | 0xbd | 0xbf => some .identity
  | 0x46 => some .eq | 0x47 => some .ne | 0x49 => some .lt
  | 0x4b => some .gt | 0x4d => some .le | 0x4f => some .ge
  | 0x61 => some .feq | 0x62 => some .fne | 0x63 => some .flt
  | 0x64 => some .fgt | 0x65 => some .fle | 0x66 => some .fge
  | 0x6a => some .add | 0x6b => some .sub | 0x6c => some .mul
  | 0x6e => some .div | 0x70 => some .rem | 0x71 => some .band
  | 0x72 => some .bor | 0x73 => some .bxor
  | 0x74 => some .shl32 | 0x76 => some .shr32
  | 0x84 => some .merge | 0x86 => some .shl | 0x88 => some .shr
  | 0xa0 => some .fadd | 0xa1 => some .fsub | 0xa2 => some .fmul | 0xa3 => some .fdiv
  | _ => none

def Alu.arity : Alu → Nat
  | .trap => 0
  | .choose => 3
  | .identity | .eqz | .abs | .neg | .sqrt | .narrow | .widen | .truncate => 1
  | _ => 2

inductive Step where
  | literal (dst : Nat) (v : Machine.Value)
  | read (dst i : Nat)
  | write (i src : Nat)
  | compute (op : Alu) (dst : Nat)
  | call (base id arity : Nat)
  | branch (test label : Nat) (yes no : List Step)

structure Method where
  args : Data
  locals : Nat
  code : List Step

structure Program where
  methods : Array Method
  entry : Nat

def lower (fs : Array Machine.Func) (locals : Nat) :
    Nat → Nat → Nat → Nat → List Machine.Ins → Option (List Step × Nat)
  | 0, _, _, _, _ => none
  | depth+1, base, results, firstLabel, body => do
    let mut sp := base
    let mut label := firstLabel
    let mut ops := []
    for ins in body do
      match ins with
      | .literal v =>
        ops := .literal sp v :: ops
        sp := sp+1
      | .read i =>
        guard (i < locals)
        ops := .read sp i :: ops
        sp := sp+1
      | .write i =>
        guard (i < locals && sp > base)
        sp := sp-1
        ops := .write i sp :: ops
      | .op code =>
        let op ← decodeOp code
        guard (sp ≥ base + op.arity)
        let dst := sp - op.arity
        ops := .compute op dst :: ops
        sp := dst + (if op.arity == 0 then 0 else 1)
      | .call id =>
        let f ← fs[id]?
        let n := f.args.length
        guard (sp ≥ base + n)
        ops := .call (sp-n) id n :: ops
        sp := sp-n+1
      | .branch tag yes no =>
        guard (sp > base)
        let n := if tag == 64 then 0 else 1
        let (ys,next) ← lower fs locals depth (sp-1) n (label+1) yes
        let (ns,last) ← lower fs locals depth (sp-1) n next no
        ops := .branch (sp-1) label ys ns :: ops
        label := last
        sp := sp-1+n
      guard (sp ≤ 256)
    guard (sp == base + results)
    return (ops.reverse,label)

def translate (m : Machine.Module) : Option Program := do
  guard (m.functions.size ≤ 256)
  let mut methods := #[]
  for f in m.functions do
    guard (f.args.length ≤ 64 && 4 ≤ f.locals.length && f.locals.length ≤ 1024)
    let n := f.args.length + f.locals.length
    let (code,_) ← lower m.functions n 256 0 1 0 f.instructions
    methods := methods.push ⟨f.args,n,code⟩
  return ⟨methods,m.entry⟩

def raw : Machine.Value → Bits
  | .word w => w.setWidth 64
  | .wide n | .double n => n

def flag (b : Bool) : Bits := if b then 1 else 0

def Alu.eval (x y z : Bits) (op : Alu) : Option Bits :=
  let a := x.setWidth 32
  let b := y.setWidth 32
  match op with
  | .trap => none
  | .choose => some (if z == 0 then y else x)
  | .identity => some x
  | .eqz => some (flag (x == 0))
  | .abs => some (Soft64.abs x)
  | .neg => some (Soft64.neg x)
  | .sqrt => some (Soft64.sqrt x)
  | .narrow => some (a.setWidth 64)
  | .widen => some (Soft64.ofWord x.toNat)
  | .truncate => some (bits (Soft64.toWord x))
  | .eq => some (flag (x == y))
  | .ne => some (flag (x != y))
  | .lt => some (flag (x < y))
  | .gt => some (flag (x > y))
  | .le => some (flag (x ≤ y))
  | .ge => some (flag (x ≥ y))
  | .feq => some (flag (Soft64.equal x y))
  | .fne => some (flag (!Soft64.equal x y))
  | .flt => some (flag (Soft64.less x y))
  | .fgt => some (flag (Soft64.less y x))
  | .fle => some (flag (Soft64.less x y || Soft64.equal x y))
  | .fge => some (flag (Soft64.less y x || Soft64.equal x y))
  | .add => some ((a+b).setWidth 64)
  | .sub => some ((a-b).setWidth 64)
  | .mul => some ((a*b).setWidth 64)
  | .div => if b == 0 then none else some ((a/b).setWidth 64)
  | .rem => if b == 0 then none else some ((a%b).setWidth 64)
  | .band => some ((a &&& b).setWidth 64)
  | .bor => some ((a ||| b).setWidth 64)
  | .bxor => some ((a ^^^ b).setWidth 64)
  | .shl32 => some ((a <<< (b.toNat % 32)).setWidth 64)
  | .shr32 => some ((a >>> (b.toNat % 32)).setWidth 64)
  | .merge => some (x ||| y)
  | .shl => some (x <<< (y.toNat % 64))
  | .shr => some (x >>> (y.toNat % 64))
  | .fadd => some (Soft64.add x y)
  | .fsub => some (Soft64.sub x y)
  | .fmul => some (Soft64.mul x y)
  | .fdiv => some (Soft64.div x y)

structure Frame where
  locals : Array Bits
  regs : Array Bits

def frame (f : Method) (args : List Bits) : Frame :=
  ⟨args.toArray ++ Array.replicate (f.locals - args.length) 0,Array.replicate 256 0⟩

def execute (p : Program) : Nat → Nat → Frame → List Step → Option (Nat × Frame)
  | 0, _, _, _ => none
  | depth+1, budget, initial, code => do
    let mut fuel := budget
    let mut st := initial
    for instr in code do
      guard (fuel > 0)
      fuel := fuel-1
      let s := st.regs
      match instr with
      | .literal dst v => st := {st with regs := s.setIfInBounds dst (raw v)}
      | .read dst i => st := {st with regs := s.setIfInBounds dst (← st.locals[i]?)}
      | .write i src => st := {st with locals := st.locals.setIfInBounds i (← s[src]?)}
      | .compute op dst =>
        let v ← op.eval (s[dst]?.getD 0) (s[dst+1]?.getD 0) (s[dst+2]?.getD 0)
        st := {st with regs := s.setIfInBounds dst v}
      | .branch test _ yes no =>
        let (left,next) ← execute p depth fuel st (if (← s[test]?) == 0 then no else yes)
        st := next
        fuel := left
      | .call base id n =>
        let f ← p.methods[id]?
        let args := (s.extract base (base+n)).toList
        guard (args.length == f.args.length)
        let (left,callee) ← execute p depth fuel (frame f args) f.code
        st := {st with regs := s.setIfInBounds base (← callee.regs[0]?)}
        fuel := left
    return (fuel,st)

def run (p : Program) (inputs : List Nat) : Option Bits := do
  let f ← p.methods[p.entry]?
  guard (f.args.length == inputs.length)
  let args ← (f.args.zip inputs).mapM fun (tag,n) => do
    guard (n < (if tag == 127 then 2^32 else 2^64))
    pure (bits n)
  let (_,st) ← execute p 512 2000000 (frame f args) f.code
  st.regs[0]?

end Sator.FloatSource.Gpu
