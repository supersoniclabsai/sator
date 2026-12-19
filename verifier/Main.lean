import Verdict

/-! Trusted driver. Only constructor names chosen here, decimal naturals
    and Booleans cross the boundary to the Lean proof elaborator. Neither
    identifiers nor paths nor any externally supplied syntax cross it. -/
open Sator Sator.Core Sator.Laws Sator.VerifySource Sator.Verdict

namespace ReplayDriver

def quoteList (f : α → String) (xs : List α) : String :=
  "[" ++ String.intercalate "," (xs.map f) ++ "]"

def quoteInst : Inst → String
  | .word n => s!".word {n.toNat}"
  | .boolean b => s!".boolean {b}"
  | .binary op a b => s!".binary .{opName op} {a} {b}"
  | .select c a b => s!".select {c} {a} {b}"
  | .call .. => "unresolvedCall"

def quoteBody (b : Body) : String :=
  s!"⟨{b.arity},{quoteList quoteInst b.code},{b.output}⟩"

def quotePlan : Native.Plan → String
  | .stack => ".stack"
  | .registers hs => ".registers " ++ quoteList (fun h => s!"⟨{h.flip},{h.raw}⟩") hs

def quoteTypes := quoteList (fun t : Ty => if t == .bit then ".bit" else ".word")

def solve (ts : List Ty) (defs : String) : String := Id.run do
  let mut s := "by\n  intro ρ good\n"
  for (t,n) in ts.zipIdx do
    if t == .bit then
      s := s ++ s!"  have _h{n} : ρ {n} = 0 ∨ ρ {n} = 1 := good {n} .bit rfl\n"
  return s ++ "  first | rfl | simp [result," ++ defs ++ ",execute,put,run,Op.eval,bit] <;> grind\n"

def replay (c : Candidate) (raw : Octets) : String := Id.run do
  let mut s := "import Verdict\nimport Lean\nopen Sator Sator.Core Sator.Laws Sator.Verdict\nset_option maxRecDepth 16384\nset_option maxHeartbeats 10000000\nset_option linter.unusedSimpArgs false\n"
  s := s ++ s!"def ts : List Ty := {quoteTypes c.root.types}\ndef src : Body := {quoteBody c.root.body}\ndef dst : Body := {quoteBody c.target}\n"
  s := s ++ s!"def plan : Native.Plan := {quotePlan c.plan}\ndef raw : Octets := {quoteList toString raw}\n"
  s := s ++ "theorem preservation : Refines (Models (CAbi.context ts)) src dst := " ++
    solve c.root.types "src,dst"
  s := s ++ "theorem payload : Native.Certified plan dst raw := " ++
    (match c.plan with | .stack => "rfl\n" | .registers _ => "by intro ops args initial; rfl\n")
  let mut evidence := "Evidence.nil"
  let mut claims := []
  for (m,n) in c.book.laws.zipIdx.reverse do
    let id := s!"lawBody{n}"
    let goal := s!"Holds (Models (CAbi.context {quoteTypes m.types})) {id}"
    s := s ++ s!"def {id} : Body := {quoteBody m.body}\ntheorem checked{n} : {goal} := " ++ solve m.types id
    claims := goal :: claims
    evidence := s!"(Evidence.cons checked{n} {evidence})"
  s := s ++ "theorem replayed : Replay ts src dst plan raw " ++ quoteList id claims ++
    " := ⟨preservation,payload," ++ evidence ++ "⟩\n"
  return s ++ "open Lean\nrun_cmd do
  for decl in [`replayed, `Sator.Verdict.accepted_sound] do
    unless (← getEnv).contains decl do throwError \"missing theorem\"
    for ax in ← Lean.collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError \"unexpected proof dependency {ax}\"
  logInfo \"TENET_KERNEL_OK\"\n"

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
    let b ← readBytes (dir / name) 1048576
    pure (b.data.toList.map UInt8.toNat)
  return ⟨← readText (dir / "sources"), ← readText (dir / "contracts"), ← readText (dir / "source.ir"),
    ← readText (dir / "target.ir"), ← readText (dir / "proof"), ← readRaw "body.x86",
    ← outputNames.mapM readRaw⟩

def verify (lean : String) (i : Input) (d : Data) : IO Unit := do
  let c ← match derive i d with
    | .ok c => pure c
    | .error e => throw (IO.userError ("source or evidence rejected: " ++ e))
  unless binding i d c do throw (IO.userError "source, contract, IR or proof binding mismatch")
  unless gate i d c do throw (IO.userError "scalar type, limit or artifact mismatch")
  let out ← IO.Process.output {cmd := lean, args := #["--stdin","-M4096","-DwarningAsError=true"]} (replay c d.x86)
  unless out.exitCode == 0 && out.stdout.trimAscii == "TENET_KERNEL_OK".toSlice && out.stderr.isEmpty do
    throw (IO.userError ("kernel replay failed\n" ++ ((out.stdout ++ out.stderr).take 2000).toString))
  IO.println s!"TENET_ACCEPT scalar {c.book.laws.length}"

end ReplayDriver

def main (args : List String) : IO Unit := do
  let lean :: dir :: entry :: count :: paths := args | throw (IO.userError "missing verifier arguments")
  let some n := count.toNat? | throw (IO.userError "invalid source count")
  unless 0 < n && n ≤ paths.length && paths.length ≤ 64 do throw (IO.userError "invalid file count")
  let sources ← (paths.take n).mapM ReplayDriver.sourceFile
  let contracts ← (paths.drop n).mapM ReplayDriver.sourceFile
  ReplayDriver.verify lean ⟨sources,contracts,entry⟩ (← ReplayDriver.readData dir)
