import FrameSafety
import Startup
import WasmBytes
import TextBytes

/-! Concrete artifacts checked with independent encoders and decoders.
    Native files include all bytes through EOF. Startup and I/O bytes are
    fixed by the model. Their OS behavior and the loader remain external. -/
namespace Sator.Artifacts
open Core Laws Certificate

structure Files where
  x86 : List Nat
  elfText : List Nat
  coffText : List Nat
  unwind : List Nat
  elfObject : List Nat
  coffObject : List Nat
  elfImage : List Nat
  peImage : List Nat
  wasm : List Nat
  c : String
  rtl : String
  ptx : String
  plan : Native.Plan

theorem c_parts {label : List Nat} {types : List Ty} {code : List Inst} {r : Nat}
    {out : Ty} {parts : List TextBytes.Parts}
    (h : TextBytes.blocks (parts.length-1) (TextBytes.cParts label types code r out) = parts) :
    CAbi.text (CAbi.name label) types code r = TextBytes.render parts.flatten := by
  rw [← TextBytes.joined h, TextBytes.c_exact]

theorem rtl_parts {label : List Nat} {types : List Ty} {code : List Inst} {r : Nat}
    {out : Ty} {parts : List TextBytes.Parts}
    (h : TextBytes.blocks (parts.length-1) (TextBytes.verilogParts label types code r out) = parts) :
    TextBytes.verilog label types code r out = TextBytes.render parts.flatten :=
  congrArg TextBytes.render (TextBytes.joined h)

theorem ptx_parts {label : List Nat} {types : List Ty} {code : List Inst} {r : Nat}
    {out : Ty} {parts : List TextBytes.Parts}
    (h : TextBytes.blocks (parts.length-1) (TextBytes.ptxParts label types code r out) = parts) :
    TextBytes.ptx label types code r out = TextBytes.render parts.flatten :=
  congrArg TextBytes.render (TextBytes.joined h)

structure Exact (label : List Nat) (types : List Ty) (out : Ty)
    (b : Body) (files : Files) : Prop where
  name : label.length ≤ 255
  slots : types.length + b.code.length ≤ 1008
  params : types.length ≤ 127
  raw : Native.Certified files.plan b files.x86
  elf : Native.wrapped .sysv types b files.x86 = files.elfText
  coff : Native.wrapped .win types b files.x86 = files.coffText
  unwind : Containers.unwind (Leaf.reservation .win (types.length + b.code.length)) = files.unwind
  elfFile : ObjectBytes.elf label types out files.elfText = files.elfObject
  coffFile : ObjectBytes.coff label types out files.coffText files.unwind = files.coffObject
  size : files.x86.length < 2^30
  linux : Startup.file false types (types.length + b.code.length) files.x86 = files.elfImage
  windows : Startup.file true types (types.length + b.code.length) files.x86 = files.peImage
  wasm : WasmBytes.moduleBytes label types b.code b.output = files.wasm
  c : CAbi.text (CAbi.name label) types b.code b.output = files.c
  rtl : TextBytes.verilog label types b.code b.output out = files.rtl
  ptx : TextBytes.ptx label types b.code b.output out = files.ptx

def RunsImage (win : Bool) (ts : List Ty) (source target : Body) (plan : Native.Plan)
    (raw file : List Nat) : Prop :=
  let n := (Startup.program win ts (ts.length + target.code.length) raw).length
  let pos := ImageBytes.start win + Startup.inputSize win ts
  Image.imageValid (ImageBytes.text win n) file.length ∧
  ∀ initial (s : Target.CPU), Models (CAbi.context ts) s.mem →
    Native.run plan target raw.length initial (file.drop pos) s =
      some (Bytes.encode (result source s.mem),
        Startup.finish win (Startup.inputSize win ts + raw.length) ++ ImageBytes.trailer win n)

theorem image {win : Bool} {ts : List Ty} {out : Ty} {source target : Body}
    {plan : Native.Plan} {raw file : List Nat}
    (valid : Valid ts out source target) (body : Native.Certified plan target raw)
    (bounded : raw.length < 2^30) (arity : ts.length ≤ 127)
    (h : Startup.file win ts (ts.length + target.code.length) raw = file) :
    RunsImage win ts source target plan raw file := by
  subst file
  have fit := Startup.fits win ts (ts.length + target.code.length) raw arity bounded
  refine ⟨ImageBytes.mapped _ _ (by omega), ?_⟩
  intro initial s args
  rw [Startup.rest]
  exact Native.observed valid body initial _ s args

def Checked (label : List Nat) (types : List Ty) (out : Ty)
    (source target : Body) (files : Files) : Prop :=
  Valid types out source target ∧ Exact label types out target files ∧
  (∀ initial, Agreement types out source target (Native.observe files.plan target files.x86 initial)) ∧
  RunsImage false types source target files.plan files.x86 files.elfImage ∧
  RunsImage true types source target files.plan files.x86 files.peImage ∧
  Native.Object .sysv types source target files.plan files.x86.length files.elfText ∧
  Native.Object .win types source target files.plan files.x86.length files.coffText ∧
  Calling.Returns .sysv types source target files.plan files.x86.length
    (ObjectBytes.slice files.elfObject 64 files.elfText.length) ∧
  Calling.Returns .win types source target files.plan files.x86.length
    (ObjectBytes.slice files.coffObject 140 files.coffText.length) ∧
  (∀ tail, Containers.readUnwind
    (ObjectBytes.slice files.coffObject (140 + files.coffText.length) 8 ++ tail) =
      some (Leaf.reservation .win (types.length + target.code.length))) ∧
  FrameSafety.SetupSafe types ∧ FrameSafety.BodySafe target files.plan files.x86 ∧
  (∀ (ρ : Env) (count lane : Nat) (data old scratch : Env) (pred : Bool)
      (σ : Type) (host : Interop.Host σ) (calls : Interop.Local σ) (w : Interop.World σ),
    Models (CAbi.context types) ρ → lane < count →
    (∀ i < types.length, data (i*count + lane) = ρ i) →
    TextBytes.Agreement types target.code target.output out ρ count lane data old scratch
      pred host calls w) ∧
  ∀ ρ, Models (CAbi.context types) ρ →
    let answer := Bytes.encode (result source ρ)
    (WasmBytes.runModule label types target.code.length
      (WasmBytes.instructions target.code types.length target.output).length
      ρ files.wasm).map Bytes.encode = some answer ∧
    (TextBytes.rtl types target.code target.output out ρ).map Bytes.encode = some answer

theorem restore {label : List Nat} {types : List Ty} {out : Ty} {b : Body} {files : Files}
    (h : Exact label types out b files) (tail : List Nat) :
    Containers.readUnwind
      (ObjectBytes.slice files.coffObject (140 + files.coffText.length) 8 ++ tail) =
    some (Leaf.reservation .win (types.length + b.code.length)) := by
  have ok := Containers.unwind_ok h.slots tail
  rw [← h.coffFile, ← h.unwind, ObjectBytes.coff_unwind _ _ _ _ _ ok.1]
  exact ok.2

theorem verified {label : List Nat} {types : List Ty} {out : Ty}
    {source target : Body} {files : Files}
    (sem : Valid types out source target) (actual : Exact label types out target files) :
    Checked label types out source target files := by
  refine ⟨sem, actual, Native.same sem actual.raw,
    image sem actual.raw actual.size actual.params actual.linux,
    image sem actual.raw actual.size actual.params actual.windows,
    Native.object sem actual.raw actual.elf,
    Native.object sem actual.raw actual.coff, ?_, ?_, restore actual, FrameSafety.setup_safe types,
    FrameSafety.body_safe sem actual.raw, ?_⟩
  · rw [← actual.elfFile, ObjectBytes.elf_text]
    exact Calling.returns sem actual.raw actual.elf actual.slots
  · rw [← actual.coffFile, ObjectBytes.coff_text]
    exact Calling.returns sem actual.raw actual.coff actual.slots
  obtain ⟨arity,Δ,ok,ret⟩ := evidence sem.transformed
  refine ⟨?_,?_⟩
  · intro ρ count lane data old scratch pred σ host calls w valid active rows
    exact TextBytes.agreement ok ret ρ count lane data old scratch pred host calls w valid active rows
  intro ρ inputs
  have params := actual.params
  have slots := actual.slots
  have wasm := WasmBytes.concrete_result files.wasm label types target.code target.output ρ
    actual.wasm.symm actual.name (by omega) (by omega) ok ret inputs
  dsimp only
  rw [sem.preserved ρ inputs, wasm.1, TextBytes.rtl_checked inputs ok ret,
      Target.comb_correct target.code types.length ρ CAbi.noCalls (Bytes.local_code ok)]
  simp only [result, arity, Option.map_some]
  constructor <;> first | rfl | trivial

theorem text_bytes {label : List Nat} {types : List Ty} {out : Ty} {b : Body} {files : Files}
    (h : Exact label types out b files) :
    CAbi.utf8 files.c = CAbi.bytes (CAbi.name label) types b.code b.output ∧
    CAbi.utf8 files.rtl = TextBytes.verilogBytes label types b.code b.output out ∧
    CAbi.utf8 files.ptx = TextBytes.ptxBytes label types b.code b.output out := by
  rw [← h.c, ← h.rtl, ← h.ptx]
  exact ⟨rfl,rfl,rfl⟩

#print axioms verified
#print axioms image
#print axioms c_parts
#print axioms rtl_parts
#print axioms ptx_parts
#print axioms text_bytes
#print axioms restore
end Sator.Artifacts
