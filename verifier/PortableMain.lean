import Verdict
import Lean

open Sator.OperaPipeline

open Lean in
run_cmd do
  for decl in [`Sator.FloatSource.WordShift.mask, `Sator.FloatSource.WordShift.source,
               `Sator.FloatSource.WordShift.masked_lane, `Sator.FloatSource.WordShift.masked_text,
               `Sator.FloatSource.WordShift.rotation,
               `Sator.FloatSource.WordShift.wasm, `Sator.FloatSource.WordShift.x86,
               `Sator.FloatSource.WordShift.lane, `Sator.FloatSource.WordShift.rom,
               `Sator.OperaPipeline.Trace.Observed.linear,
               `Sator.OperaPipeline.Portable.law_results,
               `Sator.OperaPipeline.Portable.reviewLaws_sound,
               `Sator.OperaPipeline.Portable.reviewSlots_sound,
               `Sator.OperaPipeline.Portable.reviewSlotReference_sound,
               `Sator.OperaPipeline.Portable.slotTrace_sound,
               `Sator.OperaPipeline.Portable.reference_results,
               `Sator.OperaPipeline.Portable.reviewReference_sound,
               `Sator.OperaPipeline.Portable.review_sound,
               `Sator.OperaPipeline.Portable.reviewCall_sound] do
    unless (← getEnv).contains decl do throwError "missing portable review theorem"
    for ax in ← Lean.collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unexpected portable proof dependency {ax}"

def main (args : List String) : IO Unit := do
  let root :: source :: entry :: compiler :: wasm :: elf :: ptx :: verilog :: rest := args |
    throw (IO.userError "expected a portable compiler, source, entry and all four artifacts")
  let dir := System.FilePath.mk root
  let src ← readSource source
  unless entry.utf8ByteSize + 9 ≤ 128 && src.utf8ByteSize + entry.utf8ByteSize + 10 ≤ 131072 do
    throw (IO.userError "oversize portable compiler request")
  let trusted ← assembleUnified dir true
  let lib := (← readSeed (dir / "fpu64.v").toString) ++ (← readSeed (dir / "rtl64.v").toString)
  let seed ← readSeed compiler
  let web ← readSeed wasm
  let cpu ← readSeed elf
  let gpu ← readSeed ptx
  let rtl ← readSeed verilog
  if let "laws" :: paths := rest then
    let (specs,extra) := paths.span (· != "reference")
    unless !specs.isEmpty && specs.length < 64 do throw (IO.userError "expected 1 to 63 contract files")
    let ref ← match extra with
      | [] => pure none
      | ["reference",path] => some <$> readSource path
      | _ => throw (IO.userError "invalid --all-inputs reference request")
    let contracts ← specs.mapM (fun path => readSource (System.FilePath.mk path))
    let accepted := Portable.reviewLaws trusted seed src entry contracts ref web cpu gpu rtl lib
    let some count := accepted <|> Portable.reviewSlots trusted seed src entry contracts ref web cpu gpu rtl lib |
      throw (IO.userError "--all-inputs requires matching exact F64 laws, source, reference and portable outputs")
    let kind := if ref.isSome then "reference-laws" else "laws"
    return ← IO.println s!"TENET_ACCEPT portable-binary64-{kind} {count}"
  if let ["reference",path] := rest then
    let ref ← readSource path
    unless Portable.reviewReference trusted seed src entry ref web cpu gpu rtl lib ||
        Portable.reviewSlotReference trusted seed src entry ref web cpu gpu rtl lib do
      throw (IO.userError "unsupported or mismatched F64 reference, source, portable compiler or artifact")
    return ← IO.println "TENET_ACCEPT portable-binary64-reference 0"
  if rest.isEmpty then
    unless Sator.FloatSource.Machine.Primitive.chainEntry [src] entry &&
        Portable.review trusted seed src entry web cpu gpu rtl lib do
      throw (IO.userError "unsupported F64 entry or mismatched portable compiler, trace or artifact")
    return ← IO.println "TENET_ACCEPT portable-binary64-all-inputs 0"
  let (specs,obs) := rest.span (· != "observe")
  let "observe" :: out :: inputs := obs | throw (IO.userError "missing binary64 observation")
  unless specs.length < 64 && inputs.length ≤ 64 do
    throw (IO.userError "too many contracts or binary64 arguments")
  let contracts ← specs.mapM (fun file => readSource (System.FilePath.mk file))
  let some c := Portable.reviewCall trusted seed src entry out contracts inputs web cpu gpu rtl lib |
    throw (IO.userError "invalid binary64 invocation, contract, compiler trace or artifact")
  IO.println s!"TENET_ACCEPT portable-binary64 {c.program.laws.length}"
