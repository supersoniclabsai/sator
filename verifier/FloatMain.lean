import Verdict
import Lean

/-! This file is compiled against a private assembly of FloatVerdict.
    module.rs and the evidence are only ever read as bounded data. -/
open Sator.FloatSource

open Lean in
run_cmd do
  for ax in ← Lean.collectAxioms `Sator.FloatSource.accepted_sound do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "unexpected binary64 proof dependency {ax}"

def readText (path : System.FilePath) : IO String := do
  let info ← path.symlinkMetadata
  unless info.type == .file && info.byteSize.toNat ≤ 4194304 do
    throw (IO.userError "expected bounded regular file")
  let data ← IO.FS.readBinFile path
  unless data.size == info.byteSize.toNat do throw (IO.userError "file changed during read")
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
  let (paths,rest) := paths.span (fun path => path != "observe" && path != "predict")
  unless 0 < n && n ≤ paths.length && paths.length ≤ 64 do throw (IO.userError "invalid file count")
  let (answer,inputs) ← match rest with
    | "observe"::value::xs => pure (some value,xs)
    | "predict"::xs => pure (none,xs)
    | _ => throw (IO.userError "expected concrete binary64 arguments")
  let sources ← (paths.take n).mapM source
  let contracts ← (paths.drop n).mapM source
  let r : Request := ⟨sources,contracts,name,inputs⟩
  let d ← evidence dir
  let c ← match derive r with
    | .ok c => pure c
    | .error e => throw (IO.userError ("binary64 source or evaluation rejected: " ++ e))
  -- This path belongs to the reviewed, private directory, never the bundle.
  let runtime ← readText "rotas.rs"
  unless binding r d c do throw (IO.userError "binary64 source, contract or IR mismatch")
  unless gate runtime r d c do
    unless d.moduleText == artifact runtime c.program c.entry c.id do
      throw (IO.userError "binary64 Rust artifact mismatch")
    throw (IO.userError "binary64 contract false or unsupported for these arguments")
  match answer with
  | none => IO.println s!"TENET_ACCEPT prediction {c.program.laws.length}"
  | some v =>
    unless matchesValue c v do throw (IO.userError "binary64 result mismatch")
    IO.println s!"TENET_ACCEPT binary64 {c.program.laws.length}"
