import Verdict
import Lean

/-! Run the reviewed SATOR compiler sources with a fresh heap per stage.
    The private module still needs a separate verdict on the original input. -/
open Sator.OperaPipeline

open Lean in
run_cmd do
  for decl in [`Sator.OperaPipeline.kernel_application,
               `Sator.OperaPipeline.linked_sound, `Sator.OperaPipeline.build_sound,
               `Sator.OperaPipeline.stage_sound, `Sator.OperaPipeline.gpu_sound,
               `Sator.OperaPipeline.device64_sound, `Sator.OperaPipeline.emit64_sound] do
    unless (← getEnv).contains decl do throwError "missing compilation theorem"
    for ax in ← Lean.collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unexpected compilation proof dependency {ax}"

def readSource (path : System.FilePath) : IO String := do
  let info ← path.symlinkMetadata
  unless path.extension == some "sator" && info.type == .file && info.byteSize.toNat ≤ 131072 do
    throw (IO.userError "expected a bounded regular .sator file")
  let data ← IO.FS.readBinFile path
  unless data.size == info.byteSize.toNat do throw (IO.userError "file changed during read")
  let some src := String.fromUTF8? data | throw (IO.userError "invalid UTF-8")
  return src

def main (args : List String) : IO Unit := do
  let root :: mode :: src :: entry :: paths := args | throw (IO.userError "expected OPERA directory, mode, source, entry")
  unless paths.length < 64 do throw (IO.userError "too many contracts")
  let contracts ← paths.mapM (fun p => readSource (System.FilePath.mk p))
  let dir := System.FilePath.mk root
  let text ← readSource src
  unless !entry.isEmpty && entry.utf8ByteSize ≤ 128 && text.utf8ByteSize + entry.utf8ByteSize + 1 ≤ 131072 do
    throw (IO.userError "invalid OPERA request size")
  let base ← readSource (dir / "compiler.sator")
  if mode == "kernel" then
    unless contracts.isEmpty do throw (IO.userError "mutable kernel contracts are unsupported")
    match kernel base text entry with
    | .error e => throw (IO.userError ("kernel compilation rejected: " ++ e))
    | .ok bytes =>
      IO.FS.writeBinFile "candidate.bin" ⟨bytes.toArray⟩
      return ← IO.println s!"OPERA_CANDIDATE kernel {bytes.length}"
  if mode == "ptx64" || mode == "rtl64" || mode == "elf64" then
    let reader := base ++ "\n" ++ (← readSource (dir / "float.sator"))
    let common ← if mode == "elf64" then do
      pure ((← readSource (dir / "rtl64.sator")) ++ "\n")
    else pure ""
    let writer := (← readSource (dir / "text.sator")) ++ "\n" ++ common ++
      (← readSource (dir / (mode ++ ".sator")))
    let method := if mode == "elf64" then "executable" else "compile"
    match emit64 method reader writer text entry contracts with
    | .error e => throw (IO.userError ("compilation rejected: " ++ e))
    | .ok (wasm,image) =>
      IO.FS.writeBinFile "intermediate.wasm" ⟨wasm.toArray⟩
      IO.FS.writeBinFile "candidate.bin" ⟨image.toArray⟩
      return ← IO.println s!"OPERA_CANDIDATE {mode} {image.length} {wasm.length}"
  let (reader,writer) ← match mode with
    | "linked" | "elf" =>
      let writer := if mode == "elf" then "linux.sator" else "wasm.sator"
      pure (base ++ "\n" ++ (← readSource (dir / "scalar.sator")), some (← readSource (dir / writer)))
    | "verilog" | "ptx" =>
      let reader := base ++ "\n" ++ (← readSource (dir / "scalar.sator"))
      let writer := (← readSource (dir / "text.sator")) ++ "\n" ++
        (← readSource (dir / (mode ++ ".sator")))
      pure (reader, some writer)
    | "binary64" => pure (base ++ "\n" ++ (← readSource (dir / "float.sator")), none)
    | _ => throw (IO.userError "unsupported OPERA mode")
  match build reader writer text entry contracts with
  | .error e => throw (IO.userError ("compilation rejected: " ++ e))
  | .ok bytes =>
    IO.FS.writeBinFile "candidate.bin" ⟨bytes.toArray⟩
    IO.println s!"OPERA_CANDIDATE {mode} {bytes.length}"
