import Verdict
import Lean

/-! Run only the reviewed Lean machine. The compiler text is its input.
    Write to the private review directory after both checks succeed. -/
open Sator.KernelSource.Web.Machine

open Lean in
run_cmd do
  for decl in [`Sator.KernelSource.Web.Machine.Linear.full_transfer,
               `Sator.KernelSource.Web.Machine.linear_replay,
               `Sator.KernelSource.Web.Machine.seed_sound,
               `Sator.KernelSource.Web.Machine.replay_sound] do
    unless (← getEnv).contains decl do throwError "missing seed theorem"
    for ax in ← Lean.collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unexpected seed proof dependency {ax}"

def main (args : List String) : IO Unit := do
  let [source] := args | throw (IO.userError "expected one compiler source")
  let file := System.FilePath.mk source
  let info ← file.symlinkMetadata
  unless file.extension == some "sator" && info.type == .file && info.byteSize.toNat ≤ 131064 do
    throw (IO.userError "expected a bounded regular .sator file")
  let data ← IO.FS.readBinFile file
  unless data.size == info.byteSize.toNat do throw (IO.userError "file changed during read")
  let some src := String.fromUTF8? data | throw (IO.userError "invalid UTF-8")
  match seed src with
  | .error e => throw (IO.userError ("seed rejected: " ++ e))
  | .ok (count,bytes) =>
    IO.FS.writeBinFile "seed.wasm" ⟨(bytes.map UInt8.ofNat).toArray⟩
    IO.println s!"TENET_ACCEPT self-host {count} {bytes.length}"
