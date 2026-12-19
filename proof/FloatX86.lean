import Soft64

/-! Decode the x86-64 body directly from a canonical executable. Each
    instruction here denotes a complete straight-line sequence, ending
    at the next 64-byte boundary or a control transfer. Decode the entry
    address, relative targets, frame displacements, condition codes and
    operands from bytes. No access to Wasm, source or compiler schedule.
    The caller must separately require the exact canonical file. -/
namespace Sator.FloatSource.X64
open Binary64

abbrev Bytes := List Nat

def unpack (bytes : Bytes) (atByte count : Nat) : Nat :=
  ((bytes.drop atByte).take count).foldr (fun b n => b + n*256) 0

def destination (offset : Nat) : Option Nat := do
  guard (offset ≥ 384 && offset % 64 == 0)
  return offset / 64 - 6

-- 'i' measures from the first byte after dec ebx and js rel32.
def relative (pos : Nat) (code : Bytes) (i : Nat) : Option Nat :=
  destination ((pos + i + 4 + unpack code i 4) % 2^32)

inductive Group where
  | enter (back reserve count target : Nat)
  | call (target : Nat)
  | ret | trap | nop
  | jump (target : Nat) (zero : Bool)
  | imm (v : Bits)
  | localSlot (write : Bool) (offset : Nat)
  | cmov
  | unary (op : Nat)
  | binary (op : Nat)
  | cmp (cc : Nat)
  | ucomisd (rev : Bool) (cc parity combine : Nat)

def parseInteger (bs : Bytes) : Option Group := do
  match bs with
  | 0x39::0xc8::15::cc::_ => return .cmp cc
  | 0x85::0xc9::15::0x84::_ =>
    return .binary (if bs[12]? == some 0x89 then 0xf1 else 0xf7)
  | 0x48::0x83::0xf9::32::_ => return .binary (← bs[12]?)
  | 0x48::9::0xc8::_ => return .binary 0x4809
  | 0xd3::0xe0::_ => return .binary 0xd3e0
  | 0xd3::0xe8::_ => return .binary 0xd3e8
  | 15::0xaf::0xc1::_ => return .binary 0xaf
  | op::0xc8::_ => return .binary op
  | _ => none

def parsePop (bs : Bytes) (pos : Nat) : Option Group := do
  match bs.drop 4 with
  | 0x49::0x83::0x3f::0::15::0x84::_ => return .jump (← relative pos bs 10) true
  | 0x49::0x8b::7::0x49::0x89::0x86::_ => return .localSlot true (unpack bs 10 4)
  | 0x49::0x8b::0x47::0xf8::0x49::0x8b::15::rest => parseInteger rest
  | 0xf2::0x41::15::0x10::rest =>
    match rest with
    | 0x47::0xf8::0xf2::0x41::15::op::7::_ => return .binary op
    | 7::0x66::0x41::15::0x2e::0x47::0xf8::15::cc::_ =>
      return .ucomisd true cc (← rest[14]?) (← rest[16]?)
    | 0x47::0xf8::0x66::0x41::15::0x2e::7::15::cc::_ =>
      return .ucomisd false cc (← rest[14]?) (← rest[16]?)
    | _ => none
  | _ => none

def parse (pos : Nat) (chunk : Bytes) : Option Group := do
  guard (chunk.take 4 == [0xff,0xcb,15,0x88])
  guard ((pos + unpack chunk 4 4) % 2^32 == 120)
  let bs := chunk.drop 8
  match bs with
  | 0x4d::0x8d::0xb7::_ =>
    let back := (2^32 - unpack bs 3 4) % 2^32
    return .enter back (unpack bs 10 4) (unpack bs 27 4) (← relative pos bs 40)
  | 0x45::0x85::0xed::_ => return .call (← relative pos bs 15)
  | 0x49::0x8b::0x47::0xf8::_ => return .ret
  | 0xe9::_ =>
    if (pos + 5 + unpack bs 1 4) % 2^32 == 120 then return .trap
    return .jump (← relative pos bs 1) false
  | 0x4d::0x39::0xe7::_ =>
    match bs.drop 9 with
    | 0x48::0xb8::_ => return .imm (BitVec.ofNat 64 (unpack bs 11 8))
    | 0x49::0x8b::0x86::_ => return .localSlot false (unpack bs 12 4)
    | _ => none
  | 0x49::0x83::0xef::8::_ => parsePop bs pos
  | 0x49::0x83::0xef::16::_ => return .cmov
  | 0x49::15::0xba::op::_ => return .unary op
  | 0xf2::_::15::op::_ => return .unary op
  | 0x41::0x8b::0x47::0xf8::op::_ => return .unary op
  | 0x90::_ => return .nop
  | _ => none

def condition (cc : Nat) (cf zf : Bool) : Option Bool :=
  match cc with
  | 0x92 => some cf
  | 0x93 => some (!cf)
  | 0x94 => some zf
  | 0x95 => some (!zf)
  | 0x96 => some (cf || zf)
  | 0x97 => some (!cf && !zf)
  | _ => none

def compareDouble (x y : Bits) (cc parity combine : Nat) : Option Bits := do
  let pf := isNaN x || isNaN y
  let first ← condition cc (pf || Soft64.less x y) (pf || Soft64.equal x y)
  let second := if parity == 0x9a then pf else !pf
  let flag := if combine == 0x20 then first && second
              else if combine == 8 then first || second else first
  return if flag then 1 else 0

def narrow (x : Bits) : Bits := BitVec.ofNat 64 (x.toNat % 2^32)

def unary (x : Bits) : Nat → Option Bits
  | 0x77 => some (x &&& 0x7fffffffffffffff)
  | 0x7f => some (x ^^^ 0x8000000000000000)
  | 0x51 => some (Soft64.sqrt x)
  | 0x2a => some (Soft64.ofWord x.toNat)
  | 0x10 =>
    let nonnegative := if Soft64.less 0 x then x else 0
    let upper := Soft64.ofWord (2^32 - 1)
    some (BitVec.ofNat 64 (Soft64.toWord (Soft64.minimum nonnegative upper)))
  | 0x85 => some (if narrow x == 0 then 1 else 0)
  | 0x49 => some (narrow x)
  | _ => none

def binary (x y : Bits) : Nat → Option Bits
  | 1 => some (narrow (x+y))
  | 0x29 => some (narrow (x-y))
  | 0xaf => some (narrow (x*y))
  | 0x21 => some (narrow (x &&& y))
  | 9 => some (narrow (x ||| y))
  | 0x31 => some (narrow (x ^^^ y))
  | 0xd3e0 => some (((x.setWidth 32) <<< (y.toNat % 32)).setWidth 64)
  | 0xd3e8 => some (((x.setWidth 32) >>> (y.toNat % 32)).setWidth 64)
  | 0x4809 => some (x ||| y)
  | 0xf7 => if narrow y == 0 then none else some (narrow x / narrow y)
  | 0xf1 => if narrow y == 0 then none else some (narrow x % narrow y)
  | 0xe0 => if y == 32 then some (x <<< 32) else none
  | 0xe8 => if y == 32 then some (x >>> 32) else none
  | 0x58 => some (Soft64.add x y)
  | 0x5c => some (Soft64.sub x y)
  | 0x59 => some (Soft64.mul x y)
  | 0x5e => some (Soft64.div x y)
  | _ => none

structure State where
  ip : Nat
  base : Nat
  stack : Array Bits
  returns : List (Nat × Nat)

def step (g : Group) (s : State) : Option (Bits ⊕ State) := do
  let next := {s with ip := s.ip+1}
  let sp := s.stack.size
  match g with
  | .trap => none
  | .nop => return .inr next
  | .enter back reserve n target =>
    guard (back % 8 == 0 && back ≤ 8*sp && reserve == 8*n && sp+n ≤ 1024)
    return .inr ⟨target,sp-back/8,s.stack ++ Array.replicate n 0,s.returns⟩
  | .call target =>
    guard (s.returns.length < 63)
    return .inr {s with ip := target, returns := (next.ip,s.base)::s.returns}
  | .ret =>
    let top ← s.stack.back?
    let stack := (s.stack.extract 0 s.base).push top
    match s.returns with
    | [] => return .inl (← stack[0]?)
    | (ip,base)::rest => return .inr ⟨ip,base,stack,rest⟩
  | .jump target false => return .inr {s with ip := target}
  | .jump target true =>
    let v ← s.stack.back?
    return .inr {next with ip := if v == 0 then target else next.ip, stack := s.stack.pop}
  | .imm v =>
    guard (sp < 1024)
    return .inr {next with stack := s.stack.push v}
  | .localSlot write d =>
    let i := s.base + d/8
    guard (d % 8 == 0)
    if write then
      guard (i+1 < sp)
      return .inr {next with stack := s.stack.pop.setIfInBounds i (← s.stack.back?)}
    guard (sp < 1024)
    return .inr {next with stack := s.stack.push (← s.stack[i]?)}
  | .cmov =>
    guard (sp ≥ 3)
    let index := if (← s.stack.back?) == 0 then sp-2 else sp-3
    return .inr {next with stack := s.stack.pop.pop.pop.push (← s.stack[index]?)}
  | .unary op =>
    let value ← unary (← s.stack.back?) op
    return .inr {next with stack := s.stack.pop.push value}
  | _ =>
    let x ← s.stack.pop.back?
    let y ← s.stack.back?
    let value ← match g with
      | .binary op => binary x y op
      | .cmp cc => do
        let b ← condition cc (narrow x < narrow y) (narrow x == narrow y)
        pure (if b then 1 else 0)
      | .ucomisd rev cc pf combine =>
        compareDouble (if rev then y else x) (if rev then x else y) cc pf combine
      | _ => none
    return .inr {next with stack := s.stack.pop.pop.push value}

def execute (groups : Array Group) : Nat → State → Option Bits
  | 0, _ => none
  | fuel+1, s => do
    match ← step (← groups[s.ip]?) s with
    | .inl v => return v
    | .inr t => execute groups fuel t

def argumentsFit (mask : Nat) (args : List Nat) : Option Unit := do
  for (v,i) in args.zipIdx do
    guard (v < (if mask.testBit i then 2^32 else 2^64))

def decode (image : Bytes) (arity : Nat) : Option (Nat × Array Group) := do
  guard (image.length ≥ 448 && image.length ≤ 1048576 && image.length % 64 == 0)
  guard (unpack image 146 4 == arity && arity ≤ 64)
  let ip ← destination (unpack image 162 4 - 0x400000)
  let mut groups := #[]
  let mut rest := image.drop 384
  for i in [:(image.length-384)/64] do
    groups := groups.push (← parse (392+64*i) (rest.take 64))
    rest := rest.drop 64
  return (ip,groups)

def launch (mask : Nat) (args : List Nat) (program : Option (Nat × Array Group))
    (exec : Array Group → State → Option Bits) : Option Bits := do
  guard (args.length ≤ 64)
  argumentsFit mask args
  let (ip,groups) ← program
  exec groups ⟨ip,0,(args.map (BitVec.ofNat 64)).toArray,[]⟩

def run (image : Bytes) (args : List Nat) : Option Bits :=
  launch (unpack image 152 8) args (decode image args.length) (fun groups => execute groups 2000000)

end Sator.FloatSource.X64
