import FloatPtxFile

/-! Instruction-level semantics of OPERA's sequential binary64 circuit.
    Independently decode the canonical Wasm, translate structured blocks
    to absolute ROM addresses, then execute the flat control flow with
    hardware bounds on data, return frames and instruction count. -/
namespace Sator.FloatSource.Circuit
open WasmBytes Binary64

structure Instruction where
  op : Nat
  arg : Bits := 0

abbrev Rom := Array Instruction

structure Program where
  entry : Nat
  params : Data
  rom : Rom

def flatten : Nat → List Machine.Ins → Rom → Option Rom
  | 0, _, _ => none
  | depth+1, body, initial => do
    let mut code := initial
    for ins in body do
      guard (code.size < 20000)
      match ins with
      | .literal v => code := code.push ⟨0x41,Gpu.raw v⟩
      | .read n => code := code.push ⟨0x20,bits n⟩
      | .write n => code := code.push ⟨0x21,bits n⟩
      | .call id => code := code.push ⟨0x10,bits id⟩
      | .op op => code := code.push ⟨if op == 0xfc03 then 0xfc else op,0⟩
      | .branch _ yes no =>
        let test := code.size
        code ← flatten depth yes (code.push ⟨4,0⟩)
        let jump := code.size
        guard (jump < 20000)
        code := code.setIfInBounds test ⟨4,bits (jump+1)⟩
        code ← flatten depth no (code.push ⟨5,0⟩)
        code := code.setIfInBounds jump ⟨5,bits code.size⟩
    return code

def build (name : String) (file : Data) : Option Program := do
  guard (file.length ≤ 131072 && name.utf8ByteSize ≤ 128)
  let m ← Machine.decodeModule name file
  let root ← m.functions[m.entry]?
  guard (m.functions.size ≤ 256)
  let mut rom : Rom := Array.replicate m.functions.size ⟨0,0⟩
  for i in [:m.functions.size] do
    let f ← m.functions[i]?
    let a := f.args.length
    let n := f.locals.length
    guard (a ≤ 64 && 4 ≤ n && n ≤ 255)
    let header := a * 2^24 + n * 2^16 + rom.size
    rom := rom.setIfInBounds i ⟨0xf0,bits header⟩
    rom ← flatten 256 f.instructions rom
    guard (rom.size < 20000)
    rom := rom.push ⟨11,0⟩
  return ⟨m.entry,root.args,rom⟩

structure State where
  pc : Nat
  base : Nat
  mem : Array Bits
  frames : List (Nat × Nat)

-- A step runs to the next fetch. Multi-cycle arithmetic uses the
-- register ALU specification. The hardware timing is deliberately hidden.
def issue (instr : Instruction) (s : State) : Option (Bits ⊕ State) := do
  let arg := instr.arg.toNat
  let sp := s.mem.size
  let next := {s with pc := s.pc + 1}
  match instr.op with
  | 0xf0 =>
    let args := arg / 2^24
    let n := arg / 2^16 % 256
    guard (args ≤ sp && n > 0 && sp+n ≤ 1024)
    return .inr ⟨arg % 65536,sp-args,s.mem ++ Array.replicate n 0,s.frames⟩
  | 0x10 =>
    guard (s.frames.length < 63)
    return .inr {s with pc := arg, frames := (s.base,next.pc) :: s.frames}
  | 11 =>
    let x ← s.mem.back?
    match s.frames with
    | [] => return .inl x
    | (base,pc)::rest => return .inr ⟨pc,base,(s.mem.extract 0 s.base).push x,rest⟩
  | 4 =>
    let x ← s.mem.back?
    return .inr {next with pc := if x == 0 then arg else next.pc, mem := s.mem.pop}
  | 5 => return .inr {next with pc := arg}
  | 0x41 | 0x20 =>
    guard (sp < 1024)
    let x ← if instr.op == 0x41 then some instr.arg else s.mem[s.base+arg]?
    return .inr {next with mem := s.mem.push x}
  | 0x21 =>
    guard (s.base + arg + 1 < sp)
    let x ← s.mem.back?
    return .inr {next with mem := s.mem.pop.setIfInBounds (s.base+arg) x}
  | op =>
    let alu ← Gpu.decodeOp (if op == 0xfc then 0xfc03 else op)
    guard (alu.arity ≤ sp)
    let i := sp - alu.arity
    let x := s.mem[i]?.getD 0
    let y := s.mem[i+1]?.getD 0
    let z := s.mem[i+2]?.getD 0
    guard ((op != 0x86 && op != 0x88) || y == 32)
    let v ← alu.eval x y z
    return .inr {next with mem := (s.mem.extract 0 i).push v}

def step (code : Rom) (s : State) : Option (Bits ⊕ State) := do
  issue (← code[s.pc]?) s

def execute (code : Rom) : Nat → State → Option Bits
  | 0, _ => none
  | fuel+1, s =>
    match step code s with
    | some (.inl x) => some x
    | some (.inr t) => execute code fuel t
    | none => none

def run (p : Program) (args : List Nat) : Option Bits := do
  guard (p.params.length == args.length)
  let input ← (p.params.zip args).mapM fun (tag,v) => do
    guard (v < (if tag == 127 then 2^32 else 2^64))
    return bits v
  execute p.rom 2000000 ⟨p.entry,0,input.toArray,[]⟩

end Sator.FloatSource.Circuit
