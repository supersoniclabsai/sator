import X86
import Register

/-! A bounded x86-64 decoder for the scalar register allocator. The only
    memory operands are frame words through RSP. The decoder consumes
    SETcc and its matching zero extension as one indivisible operation. -/
namespace Sator.RegisterBytes
open Core

abbrev Code := List Nat

inductive Arg where
  | reg (r : Nat)
  | imm (w : W)

inductive Ins where
  | load (dst index : Nat)
  | store (src index : Nat)
  | mov (dst : Nat) (src : Arg)
  | alu (op : Op) (dst lhs : Nat) (rhs : Arg)
  | cmp (lhs : Nat) (rhs : Arg)
  | setcc (op : Op) (dst : Nat)
  | cmov (op : Op) (dst src : Nat)

def volatile (r : Nat) : Bool := r ≤ 2 || (8 ≤ r && r ≤ 11)

def Arg.valid : Arg → Bool
  | .imm _ => true
  | .reg r => volatile r

def allowed (arity slots : Nat) : Ins → Bool
  | .load d i => volatile d && i < slots
  | .store r i => volatile r && arity ≤ i && i < slots
  | .mov d a => volatile d && a.valid
  | .alu op d r a => !Register.isCmp op && volatile d && volatile r && a.valid
  | .cmp r a => volatile r && a.valid
  | .setcc op d => Register.isCmp op && volatile d
  | .cmov op d r => Register.isCmp op && volatile d && volatile r

/-- Values to add to the reg and r/m fields. W and X are never set. -/
def rex : Code → Nat × Nat × Code
  | 0x41 :: bs => (0,8,bs)
  | 0x44 :: bs => (8,0,bs)
  | 0x45 :: bs => (8,8,bs)
  | bs => (0,0,bs)

def immediate (short : Bool) (bytes : Code) : Option (W × Code) :=
  match short, bytes with
  | true, b :: bs => some (BitVec.ofNat 32 (if b < 128 then b else 4294967040 + b), bs)
  | false, a :: b :: c :: d :: bs => some (BitVec.ofNat 32 (X86.read [a,b,c,d]), bs)
  | _, _ => none

def binary (group r : Nat) (a : Arg) : Option Ins :=
  match group with
  | 0 => some (.alu .add r r a)
  | 1 => some (.alu .bor r r a)
  | 4 => some (.alu .band r r a)
  | 5 => some (.alu .sub r r a)
  | 6 => some (.alu .bxor r r a)
  | 7 => some (.cmp r a)
  | _ => none

def extended (hi lo : Nat) (bytes : Code) : Option (Ins × Code) := do
  let op :: m :: bs := bytes | none
  guard (m ≥ 0xc0)
  let d := hi + m/8%8
  let s := lo + m%8
  if op = 0xaf then return (.alu .mul d d (.reg s), bs)
  if 0x42 ≤ op ∧ op ≤ 0x47 then
    let cc ← X86.cc (op+0x50)
    return (.cmov cc d s, bs)
  guard (d = 0)
  let cc ← X86.cc op
  let (r,b,tail) := rex bs
  let 0x0f :: 0xb6 :: m' :: rest := tail | none
  guard (m' ≥ 0xc0 ∧ r + m'/8%8 = s ∧ b + m'%8 = s)
  return (.setcc cc s, rest)

def displacement (mode : Nat) (bytes : Code) : Option (Nat × Code) :=
  match mode,bytes with
  | 0,tail => some (0,tail)
  | 1,b::tail => if b < 128 then some (b,tail) else none
  | 2,a::b::c::d::tail =>
    let n := X86.read [a,b,c,d]
    if n < 2^31 then some (n,tail) else none
  | _,_ => none

def decodeOne (bytes : Code) : Option (Ins × Code) := do
  let (hi,lo,tail) := rex bytes
  let op :: rest := tail | none
  if op = 0x0f then return ← extended hi lo rest
  if 0xb8 ≤ op ∧ op ≤ 0xbf then
    guard (hi = 0)
    let (w,bs) ← immediate false rest
    return (.mov (lo+op-0xb8) (.imm w), bs)
  let m :: bs := rest | none
  let d := hi + m/8%8
  let s := lo + m%8
  if m < 0xc0 then
    guard (s = 4 ∧ (op = 0x8b ∨ op = 0x89))
    let 0x24 :: rest := bs | none
    let (disp,tail) ← displacement (m/64) rest
    guard (disp%4 = 0)
    if op = 0x89 then return (.store d (disp/4), tail)
    return (.load d (disp/4), tail)
  if op = 0x8b then return (.mov d (.reg s), bs)
  if op = 0x6b ∨ op = 0x69 then
    let (w,tail) ← immediate (op == 0x6b) bs
    return (.alu .mul d s (.imm w), tail)
  if op = 0x83 ∨ op = 0x81 then
    let (w,tail) ← immediate (op == 0x83) bs
    return (← binary d s (.imm w), tail)
  guard (op%8 = 3 ∧ op < 0x40)
  return (← binary (op/8) d (.reg s), bs)

/-- Every successful step consumes at least one byte. The bound also
    prevents a non-consuming parser bug from causing divergence. -/
def parse (arity slots : Nat) : Nat → Code → Option (List Ins)
  | _, [] => some []
  | 0, _::_ => none
  | n+1, b::bs => do
    let (i,tail) ← decodeOne (b::bs)
    if allowed arity slots i then return i :: (← parse arity slots n tail) else none

def decode (arity slots : Nat) (bs : Code) : Option (List Ins) :=
  if bs.all (· < 256) then parse arity slots bs.length bs else none

theorem permitted {arity slots fuel : Nat} {bs : Code} {xs : List Ins}
    (ok : parse arity slots fuel bs = some xs) : ∀ i ∈ xs, allowed arity slots i := by
  induction fuel generalizing bs xs with
  | zero => cases bs <;> simp [parse] at ok; subst xs; simp
  | succ n ih =>
    cases bs with
    | nil => simp [parse] at ok; subst xs; simp
    | cons b bs =>
      cases h : decodeOne (b::bs) with
      | none => simp [parse, h] at ok
      | some p =>
        rcases p with ⟨i,tail⟩
        by_cases hi : allowed arity slots i = true
        · cases t : parse arity slots n tail with
          | none => simp [parse, h, hi, t] at ok
          | some ys =>
            simp [parse, h, hi, t] at ok
            subst xs
            exact List.forall_mem_cons.mpr ⟨hi, ih t⟩
        · simp [parse, h, hi] at ok

theorem permitted_decode {arity slots : Nat} {bs : Code} {xs : List Ins}
    (ok : decode arity slots bs = some xs) : ∀ i ∈ xs, allowed arity slots i := by
  unfold decode at ok
  split at ok
  · exact permitted ok
  · contradiction

theorem bounded_read {arity slots i d : Nat} {bs : Code} {xs : List Ins}
    (ok : decode arity slots bs = some xs) (h : Ins.load d i ∈ xs) :
    volatile d ∧ i < slots := by
  simpa [allowed] using permitted_decode ok _ h

theorem bounded_write {arity slots i r : Nat} {bs : Code} {xs : List Ins}
    (ok : decode arity slots bs = some xs) (h : Ins.store r i ∈ xs) :
    volatile r ∧ arity ≤ i ∧ i < slots := by
  simpa [allowed,and_assoc] using permitted_decode ok _ h

theorem short_offset {i : Nat} (h : i < 32) (tail : Code) :
    displacement 1 (4*i :: tail) = some (4*i,tail) := by
  simp [displacement, show 4*i < 128 by omega]

theorem full_offset {i : Nat} (h : 4*i < 2^31) (tail : Code) :
    displacement 2 (X86.le (4*i) ++ tail) = some (4*i,tail) := by
  have le : X86.read (X86.le (4*i)) = 4*i := by
    simpa using X86.read_le (4*i) [] (by omega)
  change (if X86.read (X86.le (4*i)) < 2^31 then some (X86.read (X86.le (4*i)),tail)
          else none) = _
  simp [le,h]

#print axioms bounded_read
#print axioms bounded_write
#print axioms short_offset
#print axioms full_offset
end Sator.RegisterBytes
