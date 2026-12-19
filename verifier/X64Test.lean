import FloatX86

/-! Differential test only. Read program bytes without the source or IR
    to test decoding independently of the canonical-image comparison. -/
open Sator.FloatSource

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let path :: words := line.trimAscii.toString.splitOn " " | throw (IO.userError "expected image")
    let some args := words.mapM String.toNat? | throw (IO.userError "expected raw inputs")
    let image ← IO.FS.readBinFile path
    match X64.run (image.data.toList.map UInt8.toNat) args with
    | none => IO.println "trap"
    | some x => IO.println x.toNat
