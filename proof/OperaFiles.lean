import Std

/-! Bounded readers and assembly of the reviewed OPERA sources shared
    by the two Lean drivers. The compiler directory is reviewer-owned. -/
namespace Sator.OperaPipeline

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

end Sator.OperaPipeline
