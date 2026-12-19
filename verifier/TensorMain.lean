import Verdict
import Lean

/-! Read source and module files as bounded data. Only the reviewed
    TensorPortable model and its imports participate in elaboration. -/

open Lean in
run_cmd do
  for decl in [`Sator.TensorPortable.accepted, `Sator.TensorPortable.raw_agreement,
               `Sator.TensorPortable.raw_failure, `Sator.TensorWasm.unique,
               `Sator.TensorMemory.reuse] do
    let some (.thmInfo _) := (← getEnv).find? decl | throwError "missing tensor theorem {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unexpected tensor proof dependency {ax} in {decl}"

private def readBytes (path : System.FilePath) (extension : String) (limit : Nat) :
    IO ByteArray := do
  unless path.extension == some extension do throw (IO.userError s!"expected .{extension}")
  let info ← path.symlinkMetadata
  let n := info.byteSize.toNat
  unless info.type == .file && n ≤ limit do
    throw (IO.userError "expected bounded regular file")
  IO.FS.withFile path .read fun handle => do
    let data ← handle.read (n+1).toUSize
    unless data.size == n && (← handle.read 1).isEmpty do
      throw (IO.userError "file changed during read")
    return data

def main (args : List String) : IO Unit := do
  let name :: wasm :: paths := args | throw (IO.userError "missing tensor arguments")
  unless 0 < paths.length && paths.length ≤ 1024 do
    throw (IO.userError "expected 1 to 1024 tensor sources")
  let mut budget := 16 * 1024 * 1024
  let mut sources := #[]
  for path in paths do
    let bytes ← readBytes path "sator" budget
    budget := budget - bytes.size
    let some text := String.fromUTF8? bytes | throw (IO.userError "invalid UTF-8 tensor source")
    sources := sources.push text
  let data ← readBytes wasm "wasm" (8 * 1024 * 1024)
  unless Sator.TensorWasm.accept sources.toList name (data.data.toList.map UInt8.toNat) do
    throw (IO.userError "tensor source or Wasm artifact mismatch")
  IO.println s!"TENET_ACCEPT tensor-wasm {data.size}"
