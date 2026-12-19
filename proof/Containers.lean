import Leaf

/-! Wrapper layout and unwind information for small leaf functions.
    The function body is the exact instruction sequence accepted by Leaf. -/
namespace Sator.Containers
open Core Target Leaf

def copyIn (abi : Abi) (slots i : Nat) (t : Ty) : List Nat :=
  let src := match (registers abi)[i]? with
    | some r => (if r ≥ 8 then [0x41] else []) ++ [0x8b, 0xc0 + r%8]
    | none => [0x8b,0x84,0x24] ++ X86.le (stackOffset abi slots i)
  let norm := match t with
    | .bit => [0x85,0xc0,0x0f,0x95,0xc0,0x0f,0xb6,0xc0]
    | .word => []
  src ++ norm ++ X86.encode (.store i)

def start (abi : Abi) (types : List Ty) (slots : Nat) :=
  [0x48,0x81,0xec] ++ X86.le (reservation abi slots) ++
    types.zipIdx.flatMap (fun (t,i) => copyIn abi slots i t)

def finish (abi : Abi) (slots : Nat) :=
  [0x48,0x81,0xc4] ++ X86.le (reservation abi slots) ++ [0xc3]

def text (abi : Abi) (types : List Ty) (slots : Nat) (body : List Nat) :=
  start abi types slots ++ body ++ finish abi slots

theorem payload (abi : Abi) (types : List Ty) (slots : Nat) (body suffix : List Nat) :
    (text abi types slots body ++ suffix).drop (start abi types slots).length =
    body ++ (finish abi slots ++ suffix) := by
  simp [text, List.append_assoc]

def unwind (size : Nat) : List Nat :=
  if size ≤ 128 then [1,7,1,0,7,16*(size/8 - 1)+2,0,0]
  else [1,7,2,0,7,1,size/8%256,size/8/256]

def readUnwind : List Nat → Option Nat
  | 1::7::1::0::7::byte::0::0::_ =>
    if byte%16 = 2 ∧ byte < 256 then some (8*(byte/16+1)) else none
  | 1::7::2::0::7::1::lo::hi::_ =>
    if lo < 256 ∧ hi < 256 then some (8*(lo + 256*hi)) else none
  | _ => none

theorem unwind_ok {slots : Nat} (h : slots ≤ 1008) (tail : List Nat) :
    let size := reservation .win slots
    (unwind size).length = 8 ∧ readUnwind (unwind size ++ tail) = some size := by
  have hs := space .win slots h
  dsimp only
  unfold unwind
  split <;> simp [readUnwind] <;> omega

theorem restores {slots sp : Nat} (h : slots ≤ 1008)
    (space : reservation .win slots ≤ sp) (tail : List Nat) :
    let size := reservation .win slots
    (readUnwind (unwind size ++ tail)).map (fun n => sp - size + n) = some sp := by
  dsimp only
  rw [(unwind_ok h tail).2]
  simp [Nat.sub_add_cancel space]

def atRva (base offset : Nat) := base + offset

theorem extent (base offset len pc : Nat) (h : offset ≤ pc) :
    atRva base pc < atRva base offset + len ↔ pc - offset < len := by
  unfold atRva
  omega

theorem decoded (abi : Abi) (types : List Ty) (code : List Inst) (r : Nat)
    (s : CPU) (suffix : List Nat) (cf : code.all localInst)
    (fits : ∀ x ∈ emitBody code types.length r none, X86.fits x) :
    let xs := emitBody code types.length r none
    let slots := types.length + code.length
    let wrapped := text abi types slots (xs.flatMap X86.encode)
    (X86.runBytes xs.length
      ((wrapped ++ suffix).drop (start abi types slots).length) s).map
      (fun p => (Bytes.encode p.1.eax,p.2)) =
    some (Bytes.encode (execute Bytes.zero code types.length s.mem r),
      finish abi slots ++ suffix) := by
  dsimp only
  rw [payload]
  exact bytes_result _ _ _ _ _ cf fits

#print axioms unwind_ok
#print axioms restores
#print axioms extent
#print axioms decoded
end Sator.Containers
