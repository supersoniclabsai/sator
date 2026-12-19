import VerifySource
import Artifacts

/-! The evidence language contains data only. Source IR is never decoded:
    it must equal the independent reader's canonical output. The optimized
    body and register hints are proposals, checked against that reference. -/
namespace Sator.Verdict
open Core Laws VerifySource Certificate

def opcodes : List (String × Op) :=
  [("add",.add),("sub",.sub),("mul",.mul),("band",.band),("bor",.bor),("bxor",.bxor),
   ("eq",.eq),("ne",.ne),("lt",.lt),("le",.le),("gt",.gt),("ge",.ge)]

def opName (op : Op) : String :=
  ((opcodes.find? (fun x => x.2 == op)).map Prod.fst).getD "invalid"

def instruction : Inst → String
  | .word n => s!"word {n.toNat}"
  | .boolean b => if b then "bit 1" else "bit 0"
  | .binary op a b => s!"{opName op} {a} {b}"
  | .select c a b => s!"select {c} {a} {b}"
  | .call .. => "unresolved"

def schedule (b : Body) : String :=
  String.intercalate "\n" (toString b.output :: b.code.map instruction) ++ "\n"

def typeName : Ty → String | .word => "w" | .bit => "b"

def method (tag : String) (m : Method) : String :=
  tag ++ " " ++ m.name ++ " " ++ String.join (m.types.map typeName) ++ ">" ++
    typeName m.out ++ "\n" ++ schedule m.body

def reference (entry : String) (book : Book) : String :=
  "SATOR 1 " ++ entry ++ "\n" ++ String.join (book.defs.map (method "def")) ++
    String.join (book.laws.map (method "law"))

def number (s : String) : Option Nat := do
  guard (s.length ≤ 10)
  let n ← s.toNat?
  guard (n < 2^32)
  return n

def decodeInst (line : String) : Option Inst := do
  match line.splitOn " " with
  | ["word",n] => return .word (BitVec.ofNat 32 (← number n))
  | ["bit","0"] => return .boolean false
  | ["bit","1"] => return .boolean true
  | ["select",c,a,b] => return .select (← number c) (← number a) (← number b)
  | [name,a,b] => return .binary (← opcodes.lookup name) (← number a) (← number b)
  | _ => none

def decode (n : Nat) (text : String) : Option Body := do
  let out :: lines := text.splitOn "\n" | none
  guard (lines.length ≤ 1009)
  return ⟨n, ← lines.dropLast.mapM decodeInst, ← number out⟩

def hint (h : RegisterBytes.Hint) : Char :=
  if h.flip then (if h.raw then '3' else '2') else (if h.raw then '1' else '0')

def planName : Native.Plan → String
  | .stack => "stack"
  | .registers hs => "registers " ++ String.ofList (hs.map hint)

def planOf (s : String) : Option Native.Plan := do
  let header := (s.splitOn "\n").headD ""
  if header == "stack" then return .stack
  let ["registers",hs] := header.splitOn " " | none
  guard (hs.length ≤ 4096)
  let hints ← hs.toList.mapM fun c => do
    guard ("0123".toList.contains c)
    return RegisterBytes.Hint.mk (c == '2' || c == '3') (c == '1' || c == '3')
  return .registers hints

abbrev Octets := List Nat
def bytes (s : String) : Octets := s.toUTF8.data.toList.map UInt8.toNat
def frame (ss : List String) : String :=
  String.join (ss.map fun s => toString s.utf8ByteSize ++ "\n" ++ s)

structure Input where
  sources : List String
  contracts : List String
  entry : String

structure Data where
  source : String
  contract : String
  original : String
  target : String
  proof : String
  x86 : Octets
  outputs : List Octets

structure Candidate where
  book : Book
  root : Method
  target : Body
  plan : Native.Plan

def derive (i : Input) (d : Data) : R Candidate := do
  let book ← VerifySource.read i.sources i.contracts
  let some root := book.defs.find? (·.name == i.entry) | throw "unknown scalar entry"
  let some b := decode root.types.length d.target | throw "invalid target IR"
  let some plan := planOf d.proof | throw "invalid proof plan"
  return ⟨book,root,b,plan⟩

def expected (label : Octets) (ts : List Ty) (out : Ty) (b : Body)
    (plan : Native.Plan) (raw : Octets) : Artifacts.Files :=
  let n := ts.length + b.code.length
  let sysv := Native.wrapped .sysv ts b raw
  let win := Native.wrapped .win ts b raw
  let unwind := Containers.unwind (Leaf.reservation .win n)
  ⟨raw,sysv,win,unwind,ObjectBytes.elf label ts out sysv,ObjectBytes.coff label ts out win unwind,
    Startup.file false ts n raw,Startup.file true ts n raw,WasmBytes.moduleBytes label ts b.code b.output,
    CAbi.text (CAbi.name label) ts b.code b.output,TextBytes.verilog label ts b.code b.output out,
    TextBytes.ptx label ts b.code b.output out,plan⟩

def artifacts (c : Candidate) (raw : Octets) :=
  expected (bytes c.root.name) c.root.types c.root.out c.target c.plan raw

def outputs (f : Artifacts.Files) : List Octets :=
  [f.elfObject,f.coffObject,f.elfImage,f.peImage,f.wasm,bytes f.c,bytes f.rtl,bytes f.ptx]

def wellTyped (m : Method) := typed m.types m.out m.body

def binding (i : Input) (d : Data) (c : Candidate) : Bool :=
  d.source == frame i.sources && d.contract == frame i.contracts &&
  d.original == reference i.entry c.book && d.target == schedule c.target &&
  d.proof == planName c.plan ++ "\n" ++ d.original ++ d.target

/-- Exactly one hint per instruction that consumes one. Arithmetic and
    SETcc never inspect the raw-condition bit, so require it to be clear. -/
def hintShape : List RegisterBytes.Ins → List RegisterBytes.Hint → Bool
  | [], hs => hs.isEmpty
  | inst :: rest, hs =>
    match inst with
    | .alu .. | .setcc .. =>
      match hs with
      | [] => false
      | h::tail => !h.raw && hintShape rest tail
    | .cmov .. => !hs.isEmpty && hintShape rest hs.tail
    | _ => hintShape rest hs

def planFits (b : Body) (plan : Native.Plan) (raw : Octets) : Bool :=
  match plan with
  | .stack => true
  | .registers hs =>
    (RegisterBytes.decode b.arity (b.arity + b.code.length) raw).any (hintShape · hs)

def gate (i : Input) (d : Data) (c : Candidate) : Bool :=
  binding i d c &&
  (c.book.defs ++ c.book.laws).all wellTyped &&
  wellTyped c.root && typed c.root.types c.root.out c.target && ready c.target &&
  decide ((bytes c.root.name).length ≤ 255) &&
  decide (c.root.types.length + c.target.code.length ≤ 1008) &&
  decide (c.root.types.length ≤ 127) && decide (d.x86.length < 2^30) &&
  planFits c.target c.plan d.x86 && d.outputs == outputs (artifacts c d.x86)

def claim (m : Method) := Holds (Models (CAbi.context m.types)) m.body

/-- These three obligations must be inhabited by kernel proofs, never by
    reading a success flag or trusting a certificate generator. -/
def Replay (ts : List Ty) (source target : Body) (plan : Native.Plan)
    (raw : Octets) (laws : List Prop) : Prop :=
  Refines (Models (CAbi.context ts)) source target ∧
  Native.Certified plan target raw ∧ Evidence laws

def Accepted (i : Input) (d : Data) (c : Candidate) : Prop :=
  derive i d = .ok c ∧ gate i d c ∧
  Replay c.root.types c.root.body c.target c.plan d.x86 (c.book.laws.map claim)

theorem types_sound {m : Method} (h : wellTyped m) (ρ : Env)
    (args : Models (CAbi.context m.types) ρ) : Well m.out (result m.body ρ) := by
  obtain ⟨arity,Δ,checked,out⟩ := evidence h
  unfold result
  rw [arity]
  exact check_sound CAbi.closed _ args checked _ _ out

theorem law_sound {ps : List Prop} (h : Evidence ps) : ∀ p ∈ ps, p := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro p mem
    rcases List.mem_cons.mp mem with rfl | hm
    · exact hp
    · exact ih _ hm

theorem accepted_sound {i : Input} {d : Data} {c : Candidate} (ok : Accepted i d c) :
    VerifySource.read i.sources i.contracts = .ok c.book ∧
    c.book.defs.find? (·.name == i.entry) = some c.root ∧
    d.source = frame i.sources ∧ d.contract = frame i.contracts ∧
    d.original = reference i.entry c.book ∧ d.target = schedule c.target ∧
    d.proof = planName c.plan ++ "\n" ++ d.original ++ d.target ∧
    (∀ m ∈ c.book.defs ++ c.book.laws, ∀ ρ, Models (CAbi.context m.types) ρ →
      Well m.out (result m.body ρ)) ∧
    (∀ m ∈ c.book.laws, Holds (Models (CAbi.context m.types)) m.body) ∧
    d.outputs = outputs (artifacts c d.x86) ∧
    Artifacts.Checked (bytes c.root.name) c.root.types c.root.out c.root.body c.target
      (artifacts c d.x86) := by
  obtain ⟨origin,g,refines,native,laws⟩ := ok
  simp only [gate,binding,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨⟨⟨g,name⟩,slots⟩,arity⟩,size⟩,_shape⟩,files⟩ := g
  obtain ⟨⟨⟨⟨g,all⟩,a⟩,b⟩,frameOK⟩ := g
  obtain ⟨⟨⟨⟨src,spec⟩,orig⟩,tgt⟩,proof⟩ := g
  have valid : Valid c.root.types c.root.out c.root.body c.target := ⟨a,b,frameOK,refines⟩
  have exactFiles : Artifacts.Exact (bytes c.root.name) c.root.types c.root.out c.target
      (artifacts c d.x86) :=
    ⟨name,slots,arity,native,rfl,rfl,rfl,rfl,rfl,size,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨?_,?_,src,spec,orig,tgt,proof,fun m hm => types_sound (List.all_eq_true.mp all m hm),
    fun m hm => law_sound laws (claim m) (List.mem_map.mpr ⟨m,hm,rfl⟩),files,
    Artifacts.verified valid exactFiles⟩
  all_goals
    simp only [derive,bind,Except.bind] at origin
    repeat split at origin <;> try contradiction
    all_goals cases origin; assumption

/-- Bind a separately supplied image to the same bytes as the reviewed
    bundle. The verifier reads the external file once, without executing it. -/
def externalWasm (d : Data) (image : Octets) : Bool :=
  d.outputs[4]? == some image

theorem external_wasm_sound {i : Input} {d : Data} {c : Candidate} {image : Octets}
    (ok : Accepted i d c) (same : externalWasm d image)
    (ρ : Env) (args : Models (CAbi.context c.root.types) ρ) :
    (WasmBytes.runModule (bytes c.root.name) c.root.types c.target.code.length
      (WasmBytes.instructions c.target.code c.root.types.length c.target.output).length
      ρ image).map Bytes.encode = some (Bytes.encode (result c.root.body ρ)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,files,checked⟩ := accepted_sound ok
  unfold externalWasm at same
  rw [files] at same
  have equal : (artifacts c d.x86).wasm = image := by
    exact Option.some.inj (eq_of_beq same)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,run⟩ := checked
  rw [← equal]
  exact (run ρ args).1

/-- The standalone reader emits the unoptimized linked program. Its only
    required evidence is the actual Wasm image. The original source and
    contracts come from the reviewer, and Lean constructs the schedule. -/
def directGate (book : Book) (root : Method) (image : Octets) : Bool :=
  (book.defs ++ book.laws).all wellTyped && wellTyped root &&
  decide ((bytes root.name).length ≤ 255) && decide (root.types.length ≤ 1000) &&
  decide (root.types.length + root.body.code.length ≤ 50000) &&
  image == WasmBytes.moduleBytes (bytes root.name) root.types root.body.code root.body.output

def Direct (i : Input) (book : Book) (root : Method) (image : Octets) : Prop :=
  VerifySource.read i.sources i.contracts = .ok book ∧
  book.defs.find? (·.name == i.entry) = some root ∧
  directGate book root image ∧ Evidence (book.laws.map claim)

theorem direct_sound {i : Input} {book : Book} {root : Method} {image : Octets}
    (ok : Direct i book root image) :
    VerifySource.read i.sources i.contracts = .ok book ∧
    book.defs.find? (·.name == i.entry) = some root ∧
    (∀ m ∈ book.laws, Holds (Models (CAbi.context m.types)) m.body) ∧
    ∀ ρ, Models (CAbi.context root.types) ρ →
      WasmBytes.runModule (bytes root.name) root.types root.body.code.length
        (WasmBytes.instructions root.body.code root.types.length root.body.output).length
        ρ image = some (result root.body ρ) ∧ Well root.out (result root.body ρ) := by
  obtain ⟨origin,entry,gateOK,laws⟩ := ok
  simp only [directGate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at gateOK
  obtain ⟨⟨⟨⟨⟨_,typedRoot⟩,name⟩,params⟩,slots⟩,file⟩ := gateOK
  obtain ⟨arity,Δ,checked,out⟩ := evidence typedRoot
  refine ⟨origin,entry,fun m hm => law_sound laws (claim m) (List.mem_map.mpr ⟨m,hm,rfl⟩),?_⟩
  intro ρ args
  unfold result
  rw [arity]
  exact WasmBytes.concrete_result image (bytes root.name) root.types root.body.code
    root.body.output ρ file name params slots checked out args

/-- Flat Linux x86-64 image. Reconstruct the stack schedule, all argument
    checks, the terminal write/exit stub and the complete ELF headers. -/
def elfGate (book : Book) (root : Method) (image : Octets) : Bool :=
  let raw := machineBytes root.body
  let slots := root.types.length + root.body.code.length
  (book.defs ++ book.laws).all wellTyped && wellTyped root &&
  ready root.body && decide (slots ≤ 1008) && decide (root.types.length ≤ 127) &&
  decide (raw.length < 2^30) && image == Startup.file false root.types slots raw

def DirectElf (i : Input) (book : Book) (root : Method) (image : Octets) : Prop :=
  VerifySource.read i.sources i.contracts = .ok book ∧
  book.defs.find? (·.name == i.entry) = some root ∧
  elfGate book root image ∧ Evidence (book.laws.map claim)

def LinuxImage (m : Method) (file : Octets) : Prop :=
  let slots := m.types.length + m.body.code.length
  let raw := machineBytes m.body
  file = Startup.file false m.types slots raw ∧
  4 * slots ≤ Startup.frame false slots ∧ Startup.frame false slots < 4096 ∧
  Artifacts.RunsImage false m.types m.body m.body .stack raw file

theorem elf_sound {i : Input} {book : Book} {root : Method} {image : Octets}
    (ok : DirectElf i book root image) :
    VerifySource.read i.sources i.contracts = .ok book ∧
    book.defs.find? (·.name == i.entry) = some root ∧
    (∀ m ∈ book.laws, Holds (Models (CAbi.context m.types)) m.body) ∧
    LinuxImage root image := by
  obtain ⟨origin,entry,gateOK,laws⟩ := ok
  simp only [elfGate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at gateOK
  obtain ⟨⟨⟨⟨⟨⟨_,typedRoot⟩,frame⟩,slots⟩,arity⟩,size⟩,file⟩ := gateOK
  have valid : Valid root.types root.out root.body root.body :=
    ⟨typedRoot,typedRoot,frame,fun _ _ => rfl⟩
  obtain ⟨_,lower,upper,_⟩ := Startup.frame_ok false _ slots
  refine ⟨origin,entry,fun m hm => law_sound laws (claim m) (List.mem_map.mpr ⟨m,hm,rfl⟩),
          file,lower,upper,?_⟩
  exact Artifacts.image valid (plan := .stack) rfl size arity file.symm

/-- Standalone text targets have distinct canonical byte layouts. The relation
    concerns the typed schedule rendered by each printer, before assembly or
    synthesis. It does not interpret arbitrary PTX or Verilog. -/
inductive Device where
  | verilog | ptx

def deviceBytes (target : Device) (m : Method) : Octets :=
  let emit := match target with
    | .verilog => TextBytes.verilogBytes
    | .ptx => TextBytes.ptxBytes
  emit (bytes m.name) m.types m.body.code m.body.output m.out

def deviceGate (target : Device) (book : Book) (root : Method) (image : Octets) : Bool :=
  (book.defs ++ book.laws).all wellTyped && wellTyped root &&
  decide ((bytes root.name).length ≤ 128) && decide (root.types.length ≤ 127) &&
  decide (root.types.length + root.body.code.length ≤ 1008) &&
  image == deviceBytes target root

def DirectDevice (target : Device) (i : Input) (book : Book) (root : Method) (image : Octets) : Prop :=
  VerifySource.read i.sources i.contracts = .ok book ∧
  book.defs.find? (·.name == i.entry) = some root ∧
  deviceGate target book root image ∧ Evidence (book.laws.map claim)

def DeviceImage (target : Device) (m : Method) (file : Octets) : Prop :=
  file = deviceBytes target m ∧
  match target with
  | .verilog => ∀ ρ, Models (CAbi.context m.types) ρ →
      TextBytes.rtl m.types m.body.code m.body.output m.out ρ = some (result m.body ρ)
  | .ptx => ∀ count lane data old scratch pred, lane < count →
      Models (CAbi.context m.types) (Batch.column data count lane) →
      TextBytes.runLane m.types m.body.code m.body.output count lane data old scratch pred =
        some (result m.body (Batch.column data count lane))

theorem device_sound {target : Device} {i : Input} {book : Book} {root : Method} {image : Octets}
    (ok : DirectDevice target i book root image) :
    VerifySource.read i.sources i.contracts = .ok book ∧
    book.defs.find? (·.name == i.entry) = some root ∧
    (∀ m ∈ book.laws, Holds (Models (CAbi.context m.types)) m.body) ∧
    DeviceImage target root image := by
  obtain ⟨origin,entry,gateOK,laws⟩ := ok
  simp only [deviceGate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at gateOK
  obtain ⟨⟨⟨⟨⟨_,typedRoot⟩,_⟩,_⟩,_⟩,file⟩ := gateOK
  obtain ⟨arity,Δ,checked,out⟩ := evidence typedRoot
  refine ⟨origin,entry,fun m hm => law_sound laws (claim m) (List.mem_map.mpr ⟨m,hm,rfl⟩),file,?_⟩
  cases target with
  | verilog =>
    intro ρ args
    rw [TextBytes.rtl_checked args checked out,
        Target.comb_correct _ _ _ CAbi.noCalls (Bytes.local_code checked),result,arity]
  | ptx =>
    intro count lane data old scratch pred active args
    rw [TextBytes.ptx_checked old scratch pred checked out active args,
        Batch.active _ _ _ _ _ _ _ active,result,arity]
    rfl

#print axioms device_sound

#print axioms elf_sound

#print axioms direct_sound

#print axioms external_wasm_sound
#print axioms accepted_sound
end Sator.Verdict
