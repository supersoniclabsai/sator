import Target

/-! Encodings of the accumulator operations in Target.lean. Words are written
little-endian. The ModR/M and SIB bytes select [rsp + 4*i] with a disp32.
The decoder accepts an instruction followed by an arbitrary suffix.
The OS entry, I/O, and executable headers are outside this fragment. -/
namespace Sator.X86
open Core Target

abbrev Bytes := List Nat
def le (n : Nat) : Bytes :=
  [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256]

def read (xs : Bytes) : Nat :=
  match xs with
  | a::b::c::d::_ => a + 256*b + 65536*c + 16777216*d
  | _ => 0

theorem read_le (n : Nat) (xs : Bytes) (h : n < 2^32) :
    read (le n ++ xs) = n := by
  simp [le, read]
  omega

theorem bytes_bound (n b : Nat) (h : b ∈ le n) : b < 256 := by
  simp [le] at h
  omega

def mem (i : Nat) := [0x84, 0x24] ++ le (4*i)

def alu (i : Nat) : Op → Bytes
  | .add => 0x03 :: mem i
  | .sub => 0x2b :: mem i
  | .mul => [0x0f, 0xaf] ++ mem i
  | .band => 0x23 :: mem i
  | .bor => 0x0b :: mem i
  | .bxor => 0x33 :: mem i
  | op =>
    let cc := match op with
      | .eq => 0x94 | .ne => 0x95 | .lt => 0x92
      | .le => 0x96 | .gt => 0x97 | .ge => 0x93
      | _ => 0
    [0x3b] ++ mem i ++ [0x0f, cc, 0xc0, 0x0f, 0xb6, 0xc0]

def encode : X → Bytes
  | .imm w => 0xb8 :: le w.toNat
  | .load i => 0x8b :: mem i
  | .store i => 0x89 :: mem i
  | .alu op i => alu i op
  | .cmpOne i => [0x83, 0xbc, 0x24] ++ le (4*i) ++ [1]
  | .ifNe i => [0x0f, 0x45] ++ mem i

def cc : Nat → Option Op
  | 0x92 => some .lt | 0x93 => some .ge | 0x94 => some .eq
  | 0x95 => some .ne | 0x96 => some .le | 0x97 => some .gt
  | _ => none

def slot (bs : Bytes) := read bs / 4

def decode : Bytes → Option (X × Bytes)
  | 0xb8 :: bs => some (.imm (BitVec.ofNat 32 (read bs)), bs.drop 4)
  | 0x8b :: 0x84 :: 0x24 :: bs => some (.load (slot bs), bs.drop 4)
  | 0x89 :: 0x84 :: 0x24 :: bs => some (.store (slot bs), bs.drop 4)
  | 0x83 :: 0xbc :: 0x24 :: bs => match bs.drop 4 with
    | 1 :: tail => some (.cmpOne (slot bs), tail)
    | _ => none
  | 0x0f :: 0x45 :: 0x84 :: 0x24 :: bs => some (.ifNe (slot bs), bs.drop 4)
  | 0x0f :: 0xaf :: 0x84 :: 0x24 :: bs => some (.alu .mul (slot bs), bs.drop 4)
  | 0x03 :: 0x84 :: 0x24 :: bs => some (.alu .add (slot bs), bs.drop 4)
  | 0x2b :: 0x84 :: 0x24 :: bs => some (.alu .sub (slot bs), bs.drop 4)
  | 0x23 :: 0x84 :: 0x24 :: bs => some (.alu .band (slot bs), bs.drop 4)
  | 0x0b :: 0x84 :: 0x24 :: bs => some (.alu .bor (slot bs), bs.drop 4)
  | 0x33 :: 0x84 :: 0x24 :: bs => some (.alu .bxor (slot bs), bs.drop 4)
  | 0x3b :: 0x84 :: 0x24 :: bs => match bs.drop 4 with
    | 0x0f :: c :: 0xc0 :: 0x0f :: 0xb6 :: 0xc0 :: tail =>
      (cc c).map fun op => (.alu op (slot bs), tail)
    | _ => none
  | _ => none

def fits : X → Prop
  | .imm _ => True
  | .load i | .store i | .alu _ i | .cmpOne i | .ifNe i => 4*i < 2^31

theorem le_drop (n : Nat) (tail : Bytes) : (le n ++ tail).drop 4 = tail := rfl

theorem slot_le (n : Nat) (tail : Bytes) (h : 4*n < 2^31) :
    slot (le (4*n) ++ tail) = n := by
  rw [slot, read_le _ _ (by omega)]
  omega

set_option maxHeartbeats 2000000 in
theorem invert (x : X) (tail : Bytes) (h : fits x) :
    decode (encode x ++ tail) = some (x, tail) := by
  cases x with
  | imm w =>
    simp [encode, decode, le_drop, read_le _ _ w.isLt]
  | alu op i =>
    change 4*i < 2^31 at h
    cases op <;> simp [encode, alu, mem, decode, List.append_assoc, le_drop, slot_le _ _ h, cc]
  | _ =>
    simp only [fits] at h
    simp [encode, mem, decode, List.append_assoc, le_drop, slot_le _ _ h]

def runBytes : Nat → Bytes → CPU → Option (CPU × Bytes)
  | 0, bs, s => some (s, bs)
  | n+1, bs, s => do
    let (i, tail) ← decode bs
    runBytes n tail (machine s i)

theorem runs (code : List X) (s : CPU) (tail : Bytes) (h : ∀ x ∈ code, fits x) :
    runBytes code.length (code.flatMap encode ++ tail) s =
    some (code.foldl machine s, tail) := by
  induction code generalizing s with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, runBytes, invert x _ (h x (by simp))]
    exact ih _ (fun i hi => h i (by simp [hi]))

theorem decoded_result (code : List Inst) (s : CPU) (n : Nat) (F : Calls)
    (cf : code.all localInst) (h : ∀ x ∈ emitX code n, fits x) :
    (runBytes (emitX code n).length ((emitX code n).flatMap encode) s).map (fun p => p.1.mem) =
    some (execute F code n s.mem) := by
  have r := runs (emitX code n) s [] h
  rw [List.append_nil] at r
  rw [r, Option.map_some, x_correct code n s F cf]

#print axioms decoded_result
end Sator.X86
