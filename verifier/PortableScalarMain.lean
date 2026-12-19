import Verdict
import Lean

open Sator.OperaPipeline

open Lean in
run_cmd do
  for decl in [`Sator.OperaPipeline.Trace.Observed.linear,
               `Sator.OperaPipeline.Portable.reviewScalar_sound] do
    unless (← getEnv).contains decl do throwError "missing portable scalar theorem"
    for ax in ← Lean.collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unexpected portable scalar dependency {ax}"

def main (args : List String) : IO Unit := do
  let lean :: root :: source :: entry :: compiler :: wasm :: elf :: ptx :: verilog :: specs := args |
    throw (IO.userError "expected a portable compiler, source, entry and all four artifacts")
  let src ← readSource source
  unless entry.utf8ByteSize + 7 ≤ 128 && src.utf8ByteSize + entry.utf8ByteSize + 8 ≤ 131072 &&
      specs.length < 64 do throw (IO.userError "oversize portable compiler request")
  let contracts ← specs.mapM (fun file => readSource (System.FilePath.mk file))
  let trusted ← assembleUnified root true
  let seed ← readSeed compiler
  let web ← readSeed wasm
  let cpu ← readSeed elf
  let gpu ← readSeed ptx
  let rtl ← readSeed verilog
  let some (book,_) := Portable.reviewScalar trusted seed src entry contracts web cpu gpu rtl |
    throw (IO.userError "unsupported scalar source or mismatched portable compiler, trace or artifact")
  ReplayDriver.checkLaws lean book
  IO.println s!"TENET_ACCEPT portable-scalar {book.laws.length}"
