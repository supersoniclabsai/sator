import Verdict
import Lean

/-! Run the reviewed SATOR compiler sources with a fresh heap per stage.
    The private module still needs a separate verdict on the original input. -/
open Sator.OperaPipeline

open Lean in
run_cmd do
  for decl in [`Sator.OperaPipeline.Trace.sound, `Sator.OperaPipeline.Trace.scalar_sound,
               `Sator.OperaPipeline.rebuilt_scalar,
               `Sator.OperaPipeline.rebuilt_binary64, `Sator.OperaPipeline.rebuilt_device64,
               `Sator.OperaPipeline.kernel_application,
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

def readSeed (file : String) : IO (List Nat) := do
  let file := System.FilePath.mk file
  let info ← file.symlinkMetadata
  unless info.type == .file && info.byteSize.toNat ≤ 1048576 do
    throw (IO.userError "expected a bounded regular compiler Wasm")
  let bytes ← IO.FS.readBinFile file
  unless bytes.size == info.byteSize.toNat do throw (IO.userError "compiler changed during read")
  return bytes.data.toList.map UInt8.toNat

def checkUnified (path : Option String) (mode src entry : String) (contracts : List String)
    (bytes : List UInt8) : IO Unit := do
  let some file := path | return
  let tag := match mode with
    | "linked" => "scalar:"
    | "binary64" => "binary64:"
    | _ => ""
  let name := tag ++ entry
  unless name.utf8ByteSize ≤ 128 && src.utf8ByteSize + name.utf8ByteSize + 1 ≤ 131072 do
    throw (IO.userError "oversize unified compiler request")
  let compiler ← readSource "unified.sator"
  let seed ← readSeed file
  let wasm := bytes.map UInt8.toNat
  let input := Sator.KernelSource.Web.Machine.request src entry
  let verdict := match mode with
    | "linked" => Trace.scalar compiler seed src entry contracts wasm
    | "binary64" => Trace.inspect compiler seed src name wasm [("lower64",input,wasm)]
    | "kernel" => Trace.inspect compiler seed src name wasm [("kernel_wasm",input,wasm)]
    | _ => .error "unsupported unified mode"
  match verdict with
  | .error e => throw (IO.userError ("unified compiler rejected: " ++ e))
  | .ok _ => IO.println "OPERA_UNIFIED"

def checkStages (compiler : String) (path : Option String)
    (stages : List (String × String)) : IO Unit := do
  let some file := path | return
  let seed ← readSeed file
  match Sator.KernelSource.Web.Machine.replay compiler seed with
  | .error e => throw (IO.userError ("compiler replay failed: " ++ e))
  | .ok _ =>
    for (src,name) in stages do
      match rebuild compiler seed src name with
      | .error e => throw (IO.userError ("OPERA " ++ name ++ ": " ++ e))
      | .ok _ => pure ()
    IO.println s!"OPERA_REBUILT {stages.length}"

def main (args : List String) : IO Unit := do
  let root :: mode :: src :: entry :: paths := args | throw (IO.userError "expected OPERA directory, mode, source, entry")
  let (seed,unified,paths) := match paths with
    | "--compiler-wasm" :: file :: rest => (some file,none,rest)
    | "--unified-wasm" :: file :: rest => (none,some file,rest)
    | _ => (none,none,paths)
  if unified.isSome && !["linked","binary64","kernel"].contains mode then
    throw (IO.userError "expected Wasm output for unified compilation")
  unless paths.length < 64 do throw (IO.userError "too many contracts")
  let contracts ← paths.mapM (fun p => readSource (System.FilePath.mk p))
  let dir := System.FilePath.mk root
  let text ← readSource src
  unless !entry.isEmpty && entry.utf8ByteSize ≤ 128 && text.utf8ByteSize + entry.utf8ByteSize + 1 ≤ 131072 do
    throw (IO.userError "invalid OPERA request size")
  let base ← readSource (dir / "compiler.sator")
  if mode == "kernel" then
    if seed.isSome then throw (IO.userError "review kernel seed at the final verdict")
    unless contracts.isEmpty do throw (IO.userError "mutable kernel contracts are unsupported")
    match kernel base text entry with
    | .error e => throw (IO.userError ("kernel compilation rejected: " ++ e))
    | .ok bytes =>
      checkUnified unified mode text entry contracts bytes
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
    checkStages base seed [(reader,"lower64"),(writer,method)]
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
  match writer with
  | some w => checkStages base seed [(reader,"lower_linked"),(w,"compile")]
  | none => checkStages base seed [(reader,"lower64")]
  match build reader writer text entry contracts with
  | .error e => throw (IO.userError ("compilation rejected: " ++ e))
  | .ok bytes =>
    checkUnified unified mode text entry contracts bytes
    IO.FS.writeBinFile "candidate.bin" ⟨bytes.toArray⟩
    IO.println s!"OPERA_CANDIDATE {mode} {bytes.length}"
