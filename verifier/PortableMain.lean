import Verdict
import Lean

open Sator.OperaPipeline

open Lean in
run_cmd do
  let decl := `Sator.OperaPipeline.Portable.review_sound
  unless (← getEnv).contains decl do throwError "missing portable review theorem"
  for ax in ← Lean.collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "unexpected portable proof dependency {ax}"

def main (args : List String) : IO Unit := do
  let [root, source, entry, compiler, wasm, elf, ptx, verilog] := args |
    throw (IO.userError "expected a portable compiler, source, entry and all four artifacts")
  let dir := System.FilePath.mk root
  let src ← readSource source
  unless entry.utf8ByteSize + 9 ≤ 128 && src.utf8ByteSize + entry.utf8ByteSize + 10 ≤ 131072 do
    throw (IO.userError "oversize portable compiler request")
  let trusted ← assembleUnified dir true
  let lib := (← readSeed (dir / "fpu64.v").toString) ++ (← readSeed (dir / "rtl64.v").toString)
  let seed ← readSeed compiler
  let web ← readSeed wasm
  let cpu ← readSeed elf
  let gpu ← readSeed ptx
  let rtl ← readSeed verilog
  unless Portable.review trusted seed src entry web cpu gpu rtl lib do
    throw (IO.userError "unsupported F64 entry or mismatched portable compiler, trace or artifact")
  IO.println "TENET_ACCEPT portable-binary64-all-inputs 0"
