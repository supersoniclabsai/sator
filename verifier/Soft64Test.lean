import Soft64

/-! Differential runner. Read decimal integers carrying raw input bits.
    The final field exercises decimal parsing separately from arithmetic. -/
open Sator.Binary64 Sator.Soft64

def row (a b : Nat) (input : String) : Option String := do
  let x := BitVec.ofNat 64 a
  let y := BitVec.ofNat 64 b
  let v ← decimal input
  let values := [add x y, sub x y, mul x y, div x y, rem x y, sqrt x, minimum x y,
    maximum x y, neg x, Sator.Soft64.abs x, ofWord (a % 2^32), v]
  let fields := values.map fun z => (observe z).toNat
  return String.intercalate " " ((fields ++ [toWord x, (less x y).toNat, (equal x y).toNat]).map toString)

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let [sa,sb,lit] := line.trimAscii.toString.splitOn " " | throw (IO.userError "expected a row")
    let some a := sa.toNat? | throw (IO.userError "expected integer")
    let some b := sb.toNat? | throw (IO.userError "expected integer")
    let some out := row a b lit | throw (IO.userError "expected decimal")
    IO.println out
