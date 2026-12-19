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

/- For small projected domains, build a circuit over exactly the masked
   reads. Kernel equality connects it to the schedule on arbitrary words.
   Every representative row is then reduced by the kernel. -/
structure Circuit where
  args : Array (Nat × Option (Nat × Bool)) := #[]
  locals : String := ""
  masks : Array Nat

def circuit (ts : List Ty) (b : Body) : Option Circuit := do
  let raw := fun i => ts[i]? == some Ty.word
  guard (!raw b.output)
  let mut masks := Array.replicate ts.length 0
  let mut args := #[]
  let mut locals := ""
  for (t,i) in ts.zipIdx do
    if t == .bit then
      masks := masks.set! i 1
      locals := locals ++ s!"  let _v{i} : W := _x{args.size}\n"
      args := args.push (i,none)
  let code := b.code.toArray
  for (inst,k) in b.code.zipIdx do
    locals := locals ++ s!"  let _v{ts.length+k} : W := "
    match inst with
    | .word v => locals := locals ++ toString v.toNat
    | .boolean v => locals := locals ++ s!"bit {v}"
    | .binary op a d =>
      if raw a || raw d then
        guard (op == .band)
        let (i,j,left) := if raw a then (a,d,false) else (d,a,true)
        guard (ts.length ≤ j)
        let some (.word m) := code[j-ts.length]? | none
        masks := masks.set! i (masks[i]! ||| m.toNat)
        locals := locals ++ s!"_x{args.size}"
        args := args.push (i,some (m.toNat,left))
      else locals := locals ++ s!"Op.{opName op}.eval _v{a} _v{d}"
    | .select a y n =>
      guard (!(raw a || raw y || raw n))
      locals := locals ++ s!"if _v{a} = 1 then _v{y} else _v{n}"
    | .call .. => none
    locals := locals ++ "\n"
  return ⟨args,locals ++ s!"  _v{b.output}\n",masks⟩

def circuitProof (ts : List Ty) (name : String) (c : Circuit) (masks : List Nat) : String := Id.run do
  let mut s := s!"def {name}Circuit"
  let mut linked := ""
  let mut projected := ""
  let mut lemmas := #[]
  for ((i,obs),k) in c.args.toList.zipIdx do
    s := s ++ s!" (_x{k} : W)"
    let x := s!"ρ {i}"
    let y := s!"TruthTable.word _i{i}"
    match obs with
    | none =>
      linked := linked ++ s!" ({x})"
      projected := projected ++ s!" ({y})"
      lemmas := lemmas.push s!"TruthTable.bool ({x}) (_good {i} .bit rfl)"
    | some (m,left) =>
      let arg := fun z => if left then s!" ({m} &&& {z})" else s!" ({z} &&& {m})"
      let lemma := if left then "read_left" else "read"
      linked := linked ++ arg x
      projected := projected ++ arg y
      lemmas := lemmas.push s!"TruthTable.{lemma} {masks[i]!} {m} ({x}) rfl"
  s := s ++ " : W :=\n" ++ c.locals ++
    s!"theorem {name}Linked (ρ : Env) : result {name} ρ = {name}Circuit{linked} := by rfl\n"
  s := s ++ s!"def {name}Eval"
  let mut indices := ""
  for (mask,i) in masks.zipIdx do
    s := s ++ s!" (_i{i} : Nat)"
    indices := indices ++ s!" (TruthTable.project {mask} (ρ {i})).val"
  s := s ++ s!" : W := {name}Circuit{projected}\ntheorem {name}Covered (ρ : Env) (_good : Models (CAbi.context {quoteTypes ts}) ρ) : result {name} ρ = {name}Eval{indices} := by\n  rw [{name}Linked]\n"
  if lemmas.isEmpty then return s ++ "  rfl\n"
  return s ++ s!"  unfold {name}Eval\n  simp only [" ++ String.intercalate "," lemmas.toList ++ "]\n"

def byTable (ts : List Ty) (name : String) (b : Body) (target : Option Body) :
    Option (String × String) := do
  guard (!ts.isEmpty && ts.length ≤ 9)
  let a ← circuit ts b
  let d ← match target with | some t => circuit ts t | none => some a
  let masks := (a.masks.toList.zip d.masks.toList).map fun (x,y) => x ||| y
  guard ((masks.map (· + 1)).prod ≤ 512)
  let mut defs := circuitProof ts name a masks
  if target.isSome then defs := defs ++ circuitProof ts "dst" d masks
  let mut table := s!"theorem {name}Rows : "
  let mut args := ""
  let mut proof := name ++ "Rows"
  for (mask,i) in masks.zipIdx do
    table := table ++ s!"TruthTable.every (fun i{i} => "
    args := args ++ s!" i{i}"
    proof := s!"(TruthTable.complete {proof} (TruthTable.project {mask} (ρ {i})))"
  let rhs := if target.isSome then s!"(dstEval{args})" else "1"
  table := table ++ s!"TruthTable.same ({name}Eval{args}) {rhs}"
  for m in masks.reverse do table := table ++ s!") {m+1}"
  let rewrite := if target.isSome then ",dstCovered ρ good" else ""
  return (defs ++ table ++ " := by decide +kernel\n",
    s!"by\n  intro ρ good\n  rw [{name}Covered ρ good{rewrite}]\n  exact beq_iff_eq.mp {proof}\n")

def solve (ts : List Ty) (defs : String) (source : Body) : String := Id.run do
  let mut s := "by\n  intro ρ good\n"
  for (t,n) in ts.zipIdx do
    if t == .bit then
      s := s ++ s!"  have _h{n} : ρ {n} = 0 ∨ ρ {n} = 1 := good {n} .bit rfl\n"
  let masks := source.code.any fun
    | .binary .band .. | .binary .bor .. => true
    | _ => false
  let common := "[result," ++ defs ++ ",execute,put,run,Op.eval,bit"
  if masks then
    let rules := ["mask","mask_zero","or_covered","or_covering","or_left","or_right",
                  "xor_left","xor_right","lt_right","le_right","ne_right","ne_left",
                  "not_lt_left","not_le_left"]
    let lemmas := String.join (rules.map (",Sator.ArithmeticRewrite." ++ ·))
    s := s ++ "  first\n  | simp (disch := decide) " ++ common ++ lemmas ++ "] <;> grind\n  | "
  else s := s ++ "  "
  return s ++ "simp " ++ common ++ "] <;> grind\n"

private def preamble : String := "import Verdict\nimport Lean\nopen Sator Sator.Core Sator.Laws Sator.Verdict\nopen scoped Sator.ArithmeticRewrite\nset_option maxRecDepth 16384\nset_option maxHeartbeats 10000000\nset_option linter.unusedSimpArgs false\n"

private def finish (initial : String) (laws : List Method) (direct : Bool) : String := Id.run do
  let mut s := initial
  let mut evidence := "Evidence.nil"
  let mut claims := []
  for (m,n) in laws.zipIdx.reverse do
    let id := s!"lawBody{n}"
    let goal := s!"Holds (Models (CAbi.context {quoteTypes m.types})) {id}"
    let (defs,proof) := (byTable m.types id m.body none).getD ("",solve m.types id m.body)
    s := s ++ s!"def {id} : Body := {quoteBody m.body}\n" ++ defs ++ s!"theorem checked{n} : {goal} := " ++ proof
    claims := goal :: claims
    evidence := s!"(Evidence.cons checked{n} {evidence})"
  if direct then
    s := s ++ "theorem replayed : Evidence " ++ quoteList id claims ++
      " := " ++ evidence ++ "\n"
  else
    s := s ++ "theorem replayed : Replay ts src dst plan raw " ++ quoteList id claims ++
      " := ⟨preservation,payload," ++ evidence ++ "⟩\n"
  return s ++ "open Lean\nrun_cmd do
  for decl in [`replayed, `Sator.Verdict.accepted_sound, `Sator.Verdict.external_wasm_sound, `Sator.Verdict.direct_sound, `Sator.Verdict.elf_sound, `Sator.Verdict.device_sound, `Sator.Bootstrap.module_sound, `Sator.Observation.observation_sound, `Sator.Observation.backend_bytes] do
    unless (← getEnv).contains decl do throwError \"missing theorem\"
    for ax in ← Lean.collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError \"unexpected proof dependency {ax}\"
  logInfo \"TENET_KERNEL_OK\"\n"

def replay (c : Candidate) (raw : Octets) : String := Id.run do
  let mut s := preamble
  s := s ++ s!"def ts : List Ty := {quoteTypes c.root.types}\ndef src : Body := {quoteBody c.root.body}\ndef dst : Body := {quoteBody c.target}\n"
  s := s ++ s!"def plan : Native.Plan := {quotePlan c.plan}\ndef raw : Octets := {quoteList toString raw}\n"
  -- Use definitional equality only for identical schedules. Trying to
  -- unfold two different execution trees can exhaust proof-search fuel.
  let (defs,proof) := if schedule c.root.body == schedule c.target then
    ("","by intro ρ good; rfl\n")
  else (byTable c.root.types "src" c.root.body (some c.target)).getD
    ("",solve c.root.types "src,dst" c.root.body)
  s := s ++ defs ++ "theorem preservation : Refines (Models (CAbi.context ts)) src dst := " ++ proof
  s := s ++ "theorem payload : Native.Certified plan dst raw := " ++
    (match c.plan with | .stack => "rfl\n" | .registers _ => "by intro ops args initial; rfl\n")
  return finish s c.book.laws false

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

private def kernelCheck (lean script : String) : IO Unit := do
  let out ← IO.Process.output {cmd := lean, args := #["--stdin","-M4096","-DwarningAsError=true"]} script
  unless out.exitCode == 0 && out.stdout.trimAscii == "TENET_KERNEL_OK".toSlice && out.stderr.isEmpty do
    throw (IO.userError ("kernel replay failed\n" ++ ((out.stdout ++ out.stderr).take 2000).toString))

def checkProof (lean : String) (c : Candidate) (d : Data) : IO Unit :=
  kernelCheck lean (replay c d.x86)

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
  kernelCheck lean (finish preamble book.laws true)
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
