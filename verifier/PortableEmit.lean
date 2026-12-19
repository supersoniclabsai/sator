import Verdict
import Lean

/-! Run the portable SATOR compiler to make private candidates. Only the
    subsequent independent review can authorize publication. -/
open Sator.OperaPipeline

open Lean in
run_cmd do
  let decl := `Sator.OperaPipeline.Portable.candidate_sound
  unless (← getEnv).contains decl do throwError "missing candidate theorem"
  for ax in ← Lean.collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "unexpected candidate proof dependency {ax}"

def main (args : List String) : IO Unit := do
  let [root, source, entry, compiler, mode] := args |
    throw (IO.userError "expected a portable compiler and one application")
  unless mode == "scalar" || mode == "binary64" do throw (IO.userError "unsupported portable mode")
  let dir := System.FilePath.mk root
  let src ← readSource source
  let trusted ← assembleUnified dir true
  let seed ← readSeed compiler
  let fp := mode == "binary64"
  let suffix := if fp then "64" else ""
  let library ← if fp then do
      let fpu ← readSeed (dir / "fpu64.v").toString
      let rtl ← readSeed (dir / "rtl64.v").toString
      pure (fpu ++ rtl)
    else pure []
  for (tag,path,extra) in [(mode,"app.wasm",[]),("elf" ++ suffix,"app.elf",[]),
      ("ptx" ++ suffix,"app.ptx",[]),("rtl" ++ suffix,"app.v",library)] do
    let name := tag ++ ":" ++ entry
    unless name.utf8ByteSize ≤ 128 do throw (IO.userError "oversize portable entry")
    let some file := Portable.candidate trusted seed src name extra |
      throw (IO.userError ("portable OPERA rejected " ++ tag ++ " or its compiler image"))
    IO.FS.writeBinFile path ⟨file.toArray⟩
  IO.println s!"OPERA_CANDIDATES {mode} 4"
