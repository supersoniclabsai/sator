import OperaLanes

/-! Synthetic batch with an unused word and two Boolean guard groups.
    Exercise the scheduled PTX and RTL models on the same scalar source. -/
namespace Sator.OperaLanes.Cases
open Core

def src := "def main(x: U32, y: U32, z: U32, a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, unused: U32): U32
  lo = if x < y
    x
  else
    y
  end
  hi = if y <= x
    x
  else
    y
  end
  alt = if x != y
    z
  else
    y
  end
  mid = lo * hi + alt
  mid + z
end
"

def inputs (i : Nat) : W :=
  let lane := i % 512
  match i / 512 with
  | 0 => BitVec.ofNat 32 (lane / 32)
  | 1 => BitVec.ofNat 32 ((lane / 2) % 16)
  | 2 => if lane % 2 == 1 then 0xffffffff else 1
  | 8 => 0xdeadbeef
  | _ => BitVec.ofNat 32 (lane % 2)

def old (i : Nat) : W := BitVec.ofNat 32 (i + 1)
def scratch (i j : Nat) : W := BitVec.ofNat 32 (i + j + 1000)

def exercise : Bool := Id.run do
  let .ok book := VerifySource.read [src] [] | return false
  let [m] := book.defs | return false
  let pred := fun i => i % 2 == 0
  for i in [:512] do
    let ρ := Batch.column inputs 512 i
    let x := ρ 0
    let y := ρ 1
    let z := ρ 2
    let expected := x * y + (if x == y then y else z) + z
    unless run m 512 inputs old scratch pred i == some expected do return false
    unless TextBytes.rtl m.types m.body.code m.body.output m.out ρ == some expected do return false
  for j in [3:8] do
    for bad in [2,0xffffffff] do
      let data := fun i => if i == j * 512 + 9 then bad else inputs i
      unless (run m 512 data old scratch pred 9).isNone do return false
      unless run m 512 data old scratch pred 10 == run m 512 inputs old scratch pred 10 do return false
  for i in [512:544] do
    unless run m 512 (fun _ => 99) old scratch pred i == some (old i) do return false
  return run m 0 (fun _ => 99) old scratch pred 0 == some (old 0)

#guard exercise

end Sator.OperaLanes.Cases
