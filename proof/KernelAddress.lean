import KernelWasm

/-! Execute the actual bytes of runtime function zero. Model only the
    opcodes and canonical immediate forms in that function. A missing
    memory word, a trap and malformed code all produce no address. -/
namespace Sator.KernelSource.Web.Address
open WasmBytes Core

abbrev Memory := W → Option W

def exec (mem : Memory) (ptr idx : W) : Data → List W → Option W
  | [11], [v] => some v
  | 0x20::0::xs, stack => exec mem ptr idx xs (ptr::stack)
  | 0x20::1::xs, stack => exec mem ptr idx xs (idx::stack)
  | 0x41::n::xs, stack =>
    if n < 64 then exec mem ptr idx xs (BitVec.ofNat 32 n::stack) else none
  | 0x28::2::0::xs, x::stack =>
    match mem x with
    | some w => exec mem ptr idx xs (w::stack)
    | none => none
  | 0x4f::xs, y::x::stack => exec mem ptr idx xs ((if x.toNat ≥ y.toNat then 1 else 0)::stack)
  | 4::0x40::0::11::xs, c::stack => if c = 0 then exec mem ptr idx xs stack else none
  | 0x6a::xs, y::x::stack => exec mem ptr idx xs ((x+y)::stack)
  | 0x6c::xs, y::x::stack => exec mem ptr idx xs ((x*y)::stack)
  | _, _ => none

def run (body : Data) (mem : Memory) (ptr idx : W) : Option W :=
  match readU body with
  | some (len,1::0::0x7f::xs) => if len == xs.length + 3 then exec mem ptr idx xs [] else none
  | _ => none

theorem evaluate (mem : Memory) (p i : W) :
    run checkedAddress mem p i =
      match mem p with
      | none => none
      | some n => if i.toNat ≥ n.toNat then none else some (p + (i+1)*4) := by
  have imageBytes : checkedAddress = [27,1,0,127,32,1,32,0,40,2,0,79,4,64,0,11,
      32,0,32,1,65,1,106,65,4,108,106,11] := by decide
  rw [imageBytes]
  cases hmem : mem p with
  | none => simp [run,readU,exec,hmem]
  | some n =>
    by_cases h : i.toNat ≥ n.toNat <;> simp [run,readU,exec,hmem,h]

theorem access (mem : Memory) (p i n : W) (length : mem p = some n)
    (fits : p.toNat + 4*(n.toNat+1) ≤ heapEnd) (inside : i.toNat < n.toNat) :
    ∃ addr, run checkedAddress mem p i = some addr ∧
      addr.toNat = p.toNat + 4*(i.toNat+1) ∧
      p.toNat + 4 ≤ addr.toNat ∧ addr.toNat + 4 ≤ p.toNat + 4*(n.toNat+1) := by
  obtain ⟨lo,hi,bound⟩ := access_fits fits inside
  have exactAddr : (p + (i+1)*4).toNat = p.toNat + 4*(i.toNat+1) := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_add]
    rw [show (1 : W).toNat = 1 by decide, show (4 : W).toNat = 4 by decide]
    rw [Nat.mod_eq_of_lt (show i.toNat + 1 < 2^32 by omega), Nat.mul_comm (i.toNat+1) 4,
        Nat.mod_eq_of_lt (show 4*(i.toNat+1) < 2^32 by omega), Nat.mod_eq_of_lt bound]
  refine ⟨p + (i+1)*4,?_,exactAddr,by rw [exactAddr]; exact lo,by rw [exactAddr]; exact hi⟩
  rw [evaluate,length]
  simp [Nat.not_le.mpr inside]

theorem trap (mem : Memory) (p i n : W) (length : mem p = some n)
    (outside : i.toNat ≥ n.toNat) : run checkedAddress mem p i = none := by
  rw [evaluate,length]
  simp [outside]

end Sator.KernelSource.Web.Address
