import Verdict
import Lean

/-! Run the reviewed SATOR compiler sources with a fresh heap per stage.
    The private module still needs a separate verdict on the original input. -/
open Sator.OperaPipeline

open Lean in
run_cmd do
  for decl in [`Sator.OperaPipeline.Portable.scalar_device, `Sator.OperaPipeline.Portable.fp_device,
               `Sator.OperaPipeline.Trace.sound, `Sator.OperaPipeline.Trace.scalar_sound,
               `Sator.OperaPipeline.Trace.scalar_writer, `Sator.OperaPipeline.rebuilt_scalar,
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

def readArtifact (file : String) : IO ByteArray := do
  let file := System.FilePath.mk file
  let info ← file.symlinkMetadata
  unless info.type == .file && info.byteSize.toNat ≤ 1048576 do
    throw (IO.userError "expected a bounded regular artifact")
  let bytes ← IO.FS.readBinFile file
  unless bytes.size == info.byteSize.toNat do throw (IO.userError "artifact changed during read")
  return bytes

def readSeed (file : String) : IO (List Nat) := do
  return (← readArtifact file).data.toList.map UInt8.toNat

def assembleUnified (dir : System.FilePath) (portable : Bool) : IO String := do
  let rename (file name : String) : IO String := do
    let source ← readSource (dir / file)
    let signature := "kernel def compile(input: Array(U32)): Array(U32)"
    unless (source.splitOn signature).length == 2 && (source.splitOn "compile(").length == 2 do
      throw (IO.userError "ambiguous compiler entry")
    return source.replace signature (signature.replace "compile" name)
  let front := [← rename "compiler.sator" "kernel_wasm",
    ← rename "wasm.sator" "scalar_wasm", ← readSource (dir / "scalar.sator"),
    ← readSource (dir / "float.sator")]
  if !portable then
    return String.intercalate "\n" (front ++ [← readSource (dir / "driver.sator")])
  -- Reconstruct the portable profile from reviewed files. No assembly
  -- instructions, compiler source or trace are read from the evidence.
  let writer (name : String) (aliases : List (String × String)) : IO String := do
    let src ← readSource (dir / (name ++ ".sator"))
    let src := src.replace "put(" (if name == "linux" then "elf_put(" else "device_put(")
    return aliases.foldl (fun s (a,b) => s.replace (a ++ "(") (b ++ "(")) src
  let back := [
    ← writer "linux" [("digit","elf_digit"),("finish","elf_finish"),("startup","elf_startup"),
      ("condition","elf_condition"),("instruction","elf_instruction"),("compile","scalar_elf")],
    ← writer "text" [],
    ← writer "verilog" [("width","rtl_width"),("compile","scalar_rtl")],
    ← writer "ptx" [("header","ptx_header"),("opcode","ptx_opcode"),
      ("predicate","ptx_predicate"),("compile","scalar_ptx")],
    ← writer "rtl64" [("compile","fp_rtl")],
    ← writer "ptx64" [("signature","ptx_signature"),("compile","fp_ptx")],
    ← writer "elf64" [], ← readSource (dir / "portable.sator")]
  return String.intercalate "\n" (front ++ back)

structure Backend where
  mode : String
  writer : String
  method : String
  image : List UInt8

def checkUnified (dir : System.FilePath) (path : Option String) (mode src entry : String) (contracts : List String)
    (bytes : List UInt8) (backend : Option Backend := none) : IO Unit := do
  let some file := path | return
  let tag := match mode with
    | "linked" => "scalar:"
    | "binary64" => "binary64:"
    | _ => ""
  let name := tag ++ entry
  unless name.utf8ByteSize ≤ 128 && src.utf8ByteSize + name.utf8ByteSize + 1 ≤ 131072 do
    throw (IO.userError "oversize unified compiler request")
  let seed ← readSeed file
  let compact ← assembleUnified dir false
  -- A profile guess never authorizes the file. Both paths must pass
  -- the complete translation, decoding and self-reproduction gate.
  let portable := match Sator.KernelSource.Web.check compact "compile" seed with
    | .ok _ => false
    | .error _ => true
  let compiler ← if portable then assembleUnified dir true else pure compact
  let wasm := bytes.map UInt8.toNat
  let input := Sator.KernelSource.Web.Machine.request src entry
  let verdict := match mode with
    | "linked" => Trace.scalar compiler seed src entry contracts wasm
    | "binary64" => Trace.inspect compiler seed src name wasm [("lower64",input,wasm)]
    | "kernel" => Trace.inspect compiler seed src name wasm [("kernel_wasm",input,wasm)]
    | _ => .error "unsupported unified mode"
  match verdict with
  | .error e => throw (IO.userError ("unified compiler rejected: " ++ e))
  | .ok _ =>
    if let some back := backend then
      if portable then
        let target : Portable.Target ← match back.mode with
          | "elf" | "elf64" => pure .elf
          | "ptx" | "ptx64" => pure .ptx
          | "verilog" | "rtl64" => pure .rtl
          | _ => throw (IO.userError "unsupported portable target")
        let image := back.image.map UInt8.toNat
        let emitted := if mode == "linked" then
            Portable.scalarDevice target compiler seed src entry contracts image
          else Portable.fpDevice target compiler seed src entry wasm image
        match emitted with
        | .error e => throw (IO.userError ("portable target rejected: " ++ e))
        | .ok _ => pure ()
      match rebuild compiler seed back.writer back.method with
      | .error e => throw (IO.userError ("unified writer rejected: " ++ e))
      | .ok _ => pure ()
    IO.println "OPERA_UNIFIED"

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

/-- For standalone review, pin the exact original input, contract and
    artifact bytes for the second, independent application verdict.
    This runs only in a fresh private reviewer directory. -/
def finishWasm (mode src : String) (contracts : List String) (bytes : List UInt8)
    (artifact : Option String) : IO Unit := do
  match artifact with
  | none =>
    IO.FS.writeBinFile "candidate.bin" ⟨bytes.toArray⟩
    IO.println s!"OPERA_CANDIDATE {mode} {bytes.length}"
  | some path =>
    let provided ← readArtifact path
    unless provided.data.toList == bytes do
      throw (IO.userError "supplied Wasm differs from unified compilation")
    IO.FS.createDirAll "review"
    for (text,i) in (src :: contracts).zipIdx do
      IO.FS.writeBinFile s!"review/{i}.sator" text.toUTF8
    IO.FS.writeBinFile "review/application.wasm" provided
    IO.println s!"OPERA_REVIEWED {mode} {contracts.length}"

def finishTarget (mode src : String) (contracts : List String) (wasm image : List UInt8)
    (artifact target : Option String) (library : ByteArray := ByteArray.empty) : IO Unit := do
  if let some file := target then
    let raw ← readArtifact file
    unless raw == (ByteArray.mk image.toArray ++ library) do
      throw (IO.userError "supplied device artifact differs from unified compilation")
    IO.FS.createDirAll "review"
    IO.FS.writeBinFile "review/target.bin" raw
    return ← finishWasm mode src contracts wasm artifact
  IO.FS.writeBinFile "intermediate.wasm" ⟨wasm.toArray⟩
  IO.FS.writeBinFile "candidate.bin" ⟨image.toArray⟩
  IO.println s!"OPERA_CANDIDATE {mode} {image.length} {wasm.length}"

def main (args : List String) : IO Unit := do
  let root :: mode :: src :: entry :: paths := args | throw (IO.userError "expected OPERA directory, mode, source, entry")
  let (seed,unified,artifact,paths) := match paths with
    | "--compiler-wasm" :: file :: rest => (some file,none,none,rest)
    | "--unified-wasm" :: file :: rest => (none,some file,none,rest)
    | "--review-unified" :: file :: wasm :: rest => (none,some file,some wasm,rest)
    | _ => (none,none,none,paths)
  let device := ["ptx64","rtl64","elf64"].contains mode
  let scalarTarget := unified.isSome && ["elf","ptx","verilog"].contains mode
  let (target,paths) := match paths with
    | "--device" :: file :: rest => (some file,rest)
    | _ => (none,paths)
  if target.isSome != (artifact.isSome && (device || scalarTarget)) then
    throw (IO.userError "missing or unexpected unified target")
  if unified.isSome && !device && !scalarTarget && !["linked","binary64","kernel"].contains mode then
    throw (IO.userError "unsupported unified compilation mode")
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
      checkUnified dir unified mode text entry contracts bytes
      return ← finishWasm mode text contracts bytes artifact
  if device then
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
      checkUnified dir unified "binary64" text entry contracts wasm (some ⟨mode,writer,method,image⟩)
      let library ← if mode == "rtl64" && target.isSome then do
        let top ← IO.FS.readBinFile (dir / "fpu64.v")
        let rom ← IO.FS.readBinFile (dir / "rtl64.v")
        pure (top ++ rom)
      else pure ByteArray.empty
      return ← finishTarget mode text contracts wasm image artifact target library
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
    if scalarTarget then
      let some w := writer | throw (IO.userError "missing scalar writer")
      let wasmWriter ← readSource (dir / "wasm.sator")
      match build reader (some wasmWriter) text entry contracts with
      | .error e => throw (IO.userError ("Wasm compilation rejected: " ++ e))
      | .ok wasm =>
        checkUnified dir unified "linked" text entry contracts wasm (some ⟨mode,w,"compile",bytes⟩)
        return ← finishTarget mode text contracts wasm bytes artifact target
    checkUnified dir unified mode text entry contracts bytes
    finishWasm mode text contracts bytes artifact
