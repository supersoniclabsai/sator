import Verdict

open Sator Sator.Core Sator.Laws Sator.VerifySource Sator.Verdict

namespace ReplayDriver

def readBytes (path : System.FilePath) (limit : Nat) : IO ByteArray := do
  let info ← path.symlinkMetadata
  unless info.type == .file && info.byteSize.toNat ≤ limit do
    throw (IO.userError s!"expected bounded regular file: {path}")
  let b ← IO.FS.readBinFile path
  unless b.size == info.byteSize.toNat do throw (IO.userError "file changed during read")
  return b

def readText (path : System.FilePath) : IO String := do
  let some s := String.fromUTF8? (← readBytes path 4194304) | throw (IO.userError "invalid UTF-8")
  return s

def sourceFile (p : String) : IO String := do
  let path := System.FilePath.mk p
  unless path.extension == some "sator" do throw (IO.userError "expected .sator")
  readText path

def outputNames := ["linux.o","windows.obj","linux.elf","windows.exe","module.wasm",
                    "module.c","module.v","module.ptx"]

def readData (dir : System.FilePath) : IO Data := do
  let names := ["sources","contracts","source.ir","target.ir","proof","body.x86"] ++ outputNames
  let files ← dir.readDir
  unless files.size == names.length && files.all (fun f => names.contains f.fileName) do
    throw (IO.userError "unexpected or missing evidence files")
  let readRaw := fun (name : String) => do
    let b ← readBytes (dir / name) (if name == "body.x86" then 65536 else 1048576)
    pure (b.data.toList.map UInt8.toNat)
  return ⟨← readText (dir / "sources"), ← readText (dir / "contracts"), ← readText (dir / "source.ir"),
    ← readText (dir / "target.ir"), ← readText (dir / "proof"), ← readRaw "body.x86",
    ← outputNames.mapM readRaw⟩

def review (i : Input) (d : Data) : IO Candidate := do
  let c ← match derive i d with
    | .ok c => pure c
    | .error e => throw (IO.userError ("source or evidence rejected: " ++ e))
  unless binding i d c do throw (IO.userError "source, contract, IR or proof binding mismatch")
  unless gate i d c do throw (IO.userError "scalar type, limit or artifact mismatch")
  return c

def direct (lean : String) (i : Input) (file target : String) : IO Unit := do
  let book ← match VerifySource.read i.sources i.contracts with
    | .ok b => pure b
    | .error e => throw (IO.userError ("source or contract rejected: " ++ e))
  let some root := book.defs.find? (·.name == i.entry) |
    throw (IO.userError "unknown scalar entry")
  let bytes ← readBytes file 1048576
  let image := bytes.data.toList.map UInt8.toNat
  if target == "verilog" || target == "ptx" then
    let device := if target == "ptx" then Device.ptx else Device.verilog
    unless deviceGate device book root image do
      throw (IO.userError s!"expected the exact scalar {target} artifact within device limits")
  else if target == "elf" then
    unless elfGate book root image do
      throw (IO.userError "expected the exact scalar Linux x86-64 stack image within frame limits")
  else if target == "wasm" then
    unless directGate book root image do
      throw (IO.userError "expected the exact unoptimized scalar Wasm module")
  else throw (IO.userError "unknown direct target")
  checkLaws lean book
  let kind := "direct-" ++ target
  IO.println s!"TENET_ACCEPT {kind} {book.laws.length}"

def bootstrap (lean src spec order masks file : String) : IO Unit := do
  let sources := [← sourceFile src]
  let contracts := [← sourceFile spec]
  let d ← readData order
  let e ← readData masks
  let a ← review ⟨sources,contracts,"decide_lt"⟩ d
  let b ← review ⟨sources,contracts,"disjoint"⟩ e
  unless Bootstrap.checkModule a b (← readText file) do
    throw (IO.userError "bootstrap signature, operation or Rust module mismatch")
  checkProof lean a d
  checkProof lean b e
  IO.println "TENET_ACCEPT bootstrap 2"

def readWord (s : String) : IO W := do
  let some w := number s | throw (IO.userError "expected decimal U32 observation")
  return BitVec.ofNat 32 w

def observation (c : Candidate) (request : List String) : IO String := do
  if request.isEmpty then return "scalar"
  let "observe" :: value :: inputs := request | throw (IO.userError "missing result")
  unless inputs.length == c.root.types.length do throw (IO.userError "argument count mismatch")
  let args ← inputs.mapM readWord
  unless Observation.matchesResult c args (← readWord value) do
    throw (IO.userError "argument type or scalar result mismatch")
  return "observation"

end ReplayDriver

def main (args : List String) : IO Unit := do
  if let [lean,"--bootstrap",src,spec,order,masks,file] := args then
    return ← ReplayDriver.bootstrap lean src spec order masks file
  let lean :: dir :: entry :: count :: paths := args | throw (IO.userError "missing verifier arguments")
  let some n := count.toNat? | throw (IO.userError "invalid source count")
  let (artifact,paths) := match paths with
    | kind :: file :: rest =>
      if ["elf","verilog","ptx"].contains kind then (some (kind,file),rest) else (none,paths)
    | _ => (none,paths)
  if let some (kind,_) := artifact then
    unless dir == "--direct-" ++ kind do throw (IO.userError "unexpected standalone artifact")
  else if ["--direct-elf","--direct-verilog","--direct-ptx"].contains dir then
    throw (IO.userError "missing standalone artifact")
  let (wasm,paths) := match paths with
    | "wasm" :: file :: rest => (some file,rest)
    | _ => (none,paths)
  -- Every file path passed by either launcher is absolute.
  let (paths,request) := paths.span (· != "observe")
  unless 0 < n && n ≤ paths.length && paths.length ≤ 64 do throw (IO.userError "invalid file count")
  let sources ← (paths.take n).mapM ReplayDriver.sourceFile
  let contracts ← (paths.drop n).mapM ReplayDriver.sourceFile
  if let some (kind,file) := artifact then
    unless request.isEmpty && wasm.isNone do throw (IO.userError "expected only one standalone artifact")
    return ← ReplayDriver.direct lean ⟨sources,contracts,entry⟩ file kind
  if dir == "--direct-wasm" then
    let some file := wasm | throw (IO.userError "missing direct Wasm file")
    unless request.isEmpty do throw (IO.userError "observation requires a bundle")
    return ← ReplayDriver.direct lean ⟨sources,contracts,entry⟩ file "wasm"
  let data ← ReplayDriver.readData dir
  let c ← ReplayDriver.review ⟨sources,contracts,entry⟩ data
  if let some file := wasm then
    let image ← ReplayDriver.readBytes file 1048576
    unless externalWasm data (image.data.toList.map UInt8.toNat) do
      throw (IO.userError "external Wasm artifact mismatch")
  let kind ← ReplayDriver.observation c request
  ReplayDriver.checkProof lean c data
  let kind := if wasm.isSome then kind ++ "-wasm" else kind
  IO.println s!"TENET_ACCEPT {kind} {c.book.laws.length}"
