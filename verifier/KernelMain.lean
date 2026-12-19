import Verdict
import Lean

/-! Private Lean model, original kernel sources and raw module only. -/
open Sator.KernelSource.Web
open Lean in
run_cmd do
  for decl in [`Sator.KernelSource.Web.Machine.Linear.accepted_bytes,
               `Sator.KernelSource.Web.Machine.Linear.store_eq,
               `Sator.KernelSource.Web.Machine.Linear.load_eq,
               `Sator.KernelSource.Web.Machine.Linear.full_transfer,
               `Sator.KernelSource.Web.Machine.linear_replay,
               `Sator.KernelSource.Web.Machine.Invocation.linear_sound,
               `Sator.KernelSource.Web.Machine.Compilation.Generates.linear,
               `Sator.KernelSource.Web.check_sound, `Sator.KernelSource.Web.allocation_fits,
               `Sator.KernelSource.Web.access_fits, `Sator.KernelSource.Web.Machine.code_inverse,
               `Sator.KernelSource.Web.Machine.replay_sound,
               `Sator.KernelSource.Web.Machine.Invocation.sound,
               `Sator.KernelSource.Web.Machine.Invocation.execution,
               `Sator.KernelSource.Web.Machine.Invocation.effects,
               `Sator.KernelSource.Web.Machine.Compilation.checked,
               `Sator.KernelSource.Web.Machine.Compilation.executed] do
    unless (← getEnv).contains decl do throwError "missing kernel theorem"
    for ax in ← Lean.collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unexpected kernel proof dependency {ax}"

def readBounded (path : System.FilePath) (limit : Nat) : IO ByteArray := do
  let info ← path.symlinkMetadata
  unless info.type == .file && info.byteSize.toNat ≤ limit do
    throw (IO.userError "expected bounded regular file")
  let data ← IO.FS.readBinFile path
  unless data.size == info.byteSize.toNat do throw (IO.userError "file changed during read")
  return data

def main (args : List String) : IO Unit := do
  let _ :: "--direct-wasm" :: name :: count :: "wasm" :: path :: sources := args
    | throw (IO.userError "expected kernel source and Wasm")
  let (compiler,sources) := match sources with
    | "compiler" :: seed :: files => (some seed,files)
    | _ => (none,sources)
  let (frames,sources) := match sources with
    | "replay" :: input :: output :: files => (some (input,output),files)
    | _ => (none,sources)
  let (replay,sources) := match sources with
    | [src,"self-host"] => (true,[src])
    | _ => (false,sources)
  if replay && (compiler.isSome || frames.isSome) then throw (IO.userError "conflicting replay modes")
  if replay && name != "compile" then throw (IO.userError "expected compile entry")
  unless count.toNat? == some sources.length && !sources.isEmpty && sources.length ≤ 64 do
    throw (IO.userError "invalid kernel file count")
  let mut parts := #[]
  let mut remaining := 131072
  for src in sources do
    let file := System.FilePath.mk src
    unless file.extension == some "sator" do throw (IO.userError "expected .sator")
    let data ← readBounded file remaining
    remaining := remaining - data.size
    let some text := String.fromUTF8? data | throw (IO.userError "invalid UTF-8")
    parts := parts.push text
  let data ← readBounded path 1048576
  let src := String.intercalate "\n" parts.toList
  let file := data.data.toList.map UInt8.toNat
  let (kind,verdict) ← match frames with
    | some (input,output) => do
      let args ← readBounded input 2097152
      let result ← readBounded output 4194304
      pure ("kernel-replay", Machine.Invocation.verify src name file
        (args.data.toList.map UInt8.toNat) (result.data.toList.map UInt8.toNat))
    | none =>
      pure (if replay then ("self-host",Machine.replay src file) else ("kernel-wasm",check src name file))
  match verdict with
  | .error e => throw (IO.userError ("kernel verification rejected: " ++ e))
  | .ok n =>
    if let some seed := compiler then
      -- Supplied by the reviewer from its own checkout or embedded source.
      let data ← readBounded "compiler.sator" 131064
      let some text := String.fromUTF8? data | throw (IO.userError "invalid compiler UTF-8")
      let wasm ← readBounded seed 1048576
      match Machine.Compilation.certify text (wasm.data.toList.map UInt8.toNat) src name file with
      | .error e => throw (IO.userError ("kernel compilation rejected: " ++ e))
      | .ok () => IO.println s!"TENET_ACCEPT {kind}-compiled {n}"
    else IO.println s!"TENET_ACCEPT {kind} {n}"
