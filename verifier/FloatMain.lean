import Verdict
import Lean

/-! This file is compiled against a private assembly of FloatMachine.
    module.rs and the evidence are only ever read as bounded data. -/
open Sator.FloatSource

open Lean in
run_cmd do
  for decl in [`Sator.FloatSource.WordShift.mask, `Sator.FloatSource.WordShift.source,
               `Sator.FloatSource.WordShift.masked_lane, `Sator.FloatSource.WordShift.masked_text,
               `Sator.FloatSource.WordShift.rotation,
               `Sator.FloatSource.WordShift.wasm, `Sator.FloatSource.WordShift.x86,
               `Sator.FloatSource.WordShift.lane, `Sator.FloatSource.WordShift.rom,
               `Sator.FloatSource.ExactLaw.direct_sound,
               `Sator.FloatSource.X64.Primitive.sound, `Sator.FloatSource.Circuit.Primitive.sound,
               `Sator.FloatSource.Gpu.Primitive.sound, `Sator.FloatSource.Machine.Primitive.sound, `Sator.FloatSource.accepted_sound, `Sator.FloatSource.Web.direct_sound,
               `Sator.FloatSource.Web.accepted_wasm_sound, `Sator.FloatSource.Machine.run_sound,
               `Sator.FloatSource.Machine.bundle_direct, `Sator.FloatSource.Gpu.sound,
               `Sator.FloatSource.Circuit.sound, `Sator.FloatSource.Native.sound] do
    unless (← getEnv).contains decl do throwError "missing binary64 theorem"
    for ax in ← Lean.collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unexpected binary64 proof dependency {ax}"

def readBytes (path : System.FilePath) (limit : Nat) : IO ByteArray := do
  let info ← path.symlinkMetadata
  unless info.type == .file && info.byteSize.toNat ≤ limit do
    throw (IO.userError "expected bounded regular file")
  let data ← IO.FS.readBinFile path
  unless data.size == info.byteSize.toNat do throw (IO.userError "file changed during read")
  return data

def readText (path : System.FilePath) : IO String := do
  let data ← readBytes path 4194304
  let some text := String.fromUTF8? data | throw (IO.userError "invalid UTF-8")
  return text

def source (path : String) : IO String := do
  let file := System.FilePath.mk path
  unless file.extension == some "sator" do throw (IO.userError "expected .sator")
  readText file

def evidence (dir : System.FilePath) : IO Bundle := do
  let names := ["sources","contracts","source.ir","module.rs"]
  let files ← dir.readDir
  unless files.size == names.length && files.all (fun f => names.contains f.fileName) do
    throw (IO.userError "unexpected or missing binary64 evidence files")
  return ⟨← readText (dir / "sources"), ← readText (dir / "contracts"),
    ← readText (dir / "source.ir"), ← readText (dir / "module.rs")⟩

def main (args : List String) : IO Unit := do
  let _ :: dir :: name :: count :: paths := args | throw (IO.userError "missing binary64 arguments")
  let some n := count.toNat? | throw (IO.userError "invalid source count")
  let (wasm,paths) := match paths with
    | "wasm" :: file :: rest => (some file,rest)
    | _ => (none,paths)
  let (ptx,paths) := match paths with
    | "ptx" :: file :: rest => (some file,rest)
    | _ => (none,paths)
  unless ptx.isSome == (dir == "--direct-ptx") do throw (IO.userError "unexpected PTX request")
  let (rtl,paths) := match paths with
    | "verilog" :: file :: rest => (some file,rest)
    | _ => (none,paths)
  unless rtl.isSome == (dir == "--direct-verilog") do throw (IO.userError "unexpected Verilog request")
  let (elf,paths) := match paths with
    | "elf" :: file :: rest => (some file,rest)
    | _ => (none,paths)
  unless elf.isSome == (dir == "--direct-elf") do throw (IO.userError "unexpected ELF request")
  let (paths,rest) := paths.span (fun path => path != "observe" && path != "predict" && path != "all-inputs")
  unless 0 < n && n ≤ paths.length && paths.length ≤ 64 do throw (IO.userError "invalid file count")
  if rest == ["all-inputs"] then
    unless ["--direct-wasm","--direct-ptx","--direct-verilog","--direct-elf"].contains dir do
      throw (IO.userError "all-input review requires direct Wasm")
    let some path := wasm | throw (IO.userError "missing Wasm file")
    let sources ← (paths.take n).mapM source
    let bytes ← readBytes path 1048576
    let raw := bytes.data.toList.map UInt8.toNat
    if n < paths.length then
      let [src] := sources | throw (IO.userError "--all-inputs requires one source with exact laws")
      let specs ← (paths.drop n).mapM source
      let readImage := fun path => do
        return (← readBytes path 1048576).data.toList.map UInt8.toNat
      let (target,suffix) ← match elf,ptx,rtl with
        | some path,none,none => pure (ExactLaw.Target.elf (← readImage path),"-elf")
        | none,some path,none => pure (ExactLaw.Target.ptx (← readImage path),"-ptx")
        | none,none,some path => do
          let lib := (← readBytes "hardware.v" 131072).data.toList.map UInt8.toNat
          pure (ExactLaw.Target.verilog lib (← readImage path),"-verilog")
        | none,none,none => pure (ExactLaw.Target.wasm,"")
        | _,_,_ => throw (IO.userError "expected a single device")
      let some count := ExactLaw.direct src name specs raw target |
        throw (IO.userError "--all-inputs requires matching exact F64 laws, source and artifacts")
      return ← IO.println s!"TENET_ACCEPT binary64-all-inputs{suffix} {count}"
    let supported := Machine.Primitive.chainEntry sources name
    if let some target := elf then
      let image ← readBytes target 1048576
      unless supported && X64.Primitive.check sources name raw (image.data.toList.map UInt8.toNat) do
        throw (IO.userError "unsupported binary64 primitive or mismatched Wasm or ELF artifact")
      return ← IO.println "TENET_ACCEPT binary64-all-inputs-elf 0"
    if let some target := rtl then
      let image ← readBytes target 1048576
      let lib ← readBytes "hardware.v" 131072
      unless supported && Circuit.Primitive.check (lib.data.toList.map UInt8.toNat) sources name raw
          (image.data.toList.map UInt8.toNat) do
        throw (IO.userError "unsupported binary64 primitive or mismatched Wasm or Verilog artifact")
      return ← IO.println "TENET_ACCEPT binary64-all-inputs-verilog 0"
    if let some target := ptx then
      let image ← readBytes target 1048576
      unless supported && Gpu.Primitive.check sources name raw (image.data.toList.map UInt8.toNat) do
        throw (IO.userError "unsupported binary64 primitive or mismatched Wasm or PTX artifact")
      return ← IO.println "TENET_ACCEPT binary64-all-inputs-ptx 0"
    unless supported && Machine.Primitive.check sources name raw do
      throw (IO.userError "expected a matching F64 Wasm entry with two parameters and a supported arithmetic chain or direct min/max")
    return ← IO.println "TENET_ACCEPT binary64-all-inputs 0"
  let (answer,inputs) ← match rest with
    | "observe"::value::xs => pure (some value,xs)
    | "predict"::xs => pure (none,xs)
    | _ => throw (IO.userError "expected concrete binary64 arguments")
  let sources ← (paths.take n).mapM source
  let contracts ← (paths.drop n).mapM source
  let r : Request := ⟨sources,contracts,name,inputs⟩
  let c ← match derive r with
    | .ok c => pure c
    | .error e => throw (IO.userError ("binary64 source or evaluation rejected: " ++ e))
  let direct := dir == "--direct-wasm" || dir == "--direct-ptx" || dir == "--direct-verilog" || dir == "--direct-elf"
  if direct then
    unless answer.isSome && (wasm.isSome || ptx.isSome || rtl.isSome || elf.isSome) do throw (IO.userError "expected a file and an observation")
    unless c.entry.decl.name == r.name do throw (IO.userError "binary64 entry mismatch")
    unless c.program.laws.all (holds c.program c.entry c.args) do
      throw (IO.userError "binary64 contract false or unsupported for these arguments")
  else
    let d ← evidence dir
    -- This path belongs to the reviewed, private directory, never the bundle.
    let runtime ← readText "rotas.rs"
    unless binding r d c do throw (IO.userError "binary64 source, contract or IR mismatch")
    unless gate runtime r d c do
      unless d.moduleText == artifact runtime c.program c.entry c.id do
        throw (IO.userError "binary64 Rust artifact mismatch")
      throw (IO.userError "binary64 contract false or unsupported for these arguments")
  match answer with
  | none =>
    if wasm.isSome then throw (IO.userError "Wasm requires an observation")
    IO.println s!"TENET_ACCEPT prediction {c.program.laws.length}"
  | some v =>
    unless matchesValue c v do throw (IO.userError "binary64 result mismatch")
    if wasm.isSome || ptx.isSome || rtl.isSome || elf.isSome then
      let raw ← match wasm with
        | some path => do
          let file ← readBytes path 1048576
          pure (file.data.toList.map UInt8.toNat)
        | none => do
          let some data := Web.image c.program r.name c.id |
            throw (IO.userError "unsupported binary64 Wasm intermediate")
          pure data
      unless Web.checkBytes c raw do
        throw (IO.userError "binary64 Wasm artifact mismatch or unsupported operation")
      unless Machine.agrees c raw do
        throw (IO.userError "binary64 Wasm execution failed or disagrees with the source")
      if let some path := elf then
        let file ← readBytes path 1048576
        unless Native.check c raw (file.data.toList.map UInt8.toNat) do
          throw (IO.userError "binary64 ELF artifact, limits or modeled execution mismatch")
        return ← IO.println s!"TENET_ACCEPT direct-binary64-elf {c.program.laws.length}"
      if let some path := rtl then
        let file ← readBytes path 1048576
        -- Installed by the reviewer from its own trusted hardware sources.
        let lib ← readBytes "hardware.v" 131072
        unless Circuit.check (lib.data.toList.map UInt8.toNat) c raw (file.data.toList.map UInt8.toNat) do
          throw (IO.userError "binary64 Verilog artifact, limits or ROM execution mismatch")
        return ← IO.println s!"TENET_ACCEPT direct-binary64-verilog {c.program.laws.length}"
      if let some path := ptx then
        let file ← readBytes path 1048576
        unless Gpu.check c raw (file.data.toList.map UInt8.toNat) do
          throw (IO.userError "binary64 PTX artifact, limits or register execution mismatch")
        return ← IO.println s!"TENET_ACCEPT direct-binary64-ptx {c.program.laws.length}"
      let kind := if direct then "direct-binary64-wasm" else "binary64-wasm"
      IO.println s!"TENET_ACCEPT {kind} {c.program.laws.length}"
    else IO.println s!"TENET_ACCEPT binary64 {c.program.laws.length}"
