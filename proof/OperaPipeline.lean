import KernelInvocation
import OperaTypes

/-! Run the original OPERA readers and writer as SATOR source in Lean.
    Check the complete U32 vector before the writer sees it, including
    operands and unused fields that need not survive Wasm encoding. -/
namespace Sator.OperaPipeline
open KernelSource KernelSource.Web KernelSource.Web.Machine WasmBytes

def stage (src entry : String) (input : Data) : R Data :=
  match KernelSource.read src with
  | .error e => .error e
  | .ok book =>
    match book.findIdx? (·.name == entry) with
    | none => .error "missing OPERA entry"
    | some id =>
      match translate book book with
      | .error e => .error e
      | .ok ms =>
        match invokeWords ms id input budget with
        | none => .error "OPERA rejected input, trapped or exceeded limits"
        | some words => .ok words

def Ran (src entry : String) (input out : Data) : Prop :=
  ∃ book ms id, KernelSource.read src = .ok book ∧
    book.findIdx? (·.name == entry) = some id ∧ Linked book book ms ∧
    invokeWords ms id input budget = some out

theorem stage_sound {src entry : String} {input out : Data}
    (ok : stage src entry input = .ok out) : Ran src entry input out := by
  unfold stage at ok
  split at ok
  · contradiction
  rename_i book hr
  split at ok
  · contradiction
  rename_i id hi
  split at ok
  · contradiction
  rename_i ms ht
  split at ok
  · contradiction
  rename_i words run
  cases ok
  exact ⟨book,ms,id,hr,hi,translate_sound ht,run⟩

def record : Core.Inst → Option Data
  | .word n => some [0,n.toNat,0,0]
  | .boolean b => some [1,(Core.bit b).toNat,0,0]
  | .select c a b => some [2,c,a,b]
  | .binary op a b => some [OperaWasm.tag op,a,b,0]
  | .call .. => none

def wire (m : VerifySource.Method) : Option Data := do
  let label := m.name.toUTF8.data.toList.map UInt8.toNat
  let header := [label.length,m.types.length,m.body.code.length,m.body.output,
                 OperaWasm.kind (some m.out)]
  let params := m.types.map (fun t => OperaWasm.kind (some t))
  return header ++ label ++ params ++ (← m.body.code.mapM record).flatten

def linked (reader writer src entry : String) (contracts : List String) : R Data :=
  match VerifySource.read [src] contracts with
  | .error e => .error e
  | .ok book =>
    match book.defs.find? (·.name == entry) with
    | none => .error "missing scalar entry"
    | some root =>
      match stage reader "lower_linked" (request src entry) with
      | .error e => .error e
      | .ok mir =>
        if wire root == some mir then stage writer "compile" mir
        else .error "OPERA MIR disagrees with linked source"

theorem linked_sound {reader writer src entry : String} {contracts : List String} {file : Data}
    (ok : linked reader writer src entry contracts = .ok file) :
    ∃ book root mir, VerifySource.read [src] contracts = .ok book ∧
      book.defs.find? (·.name == entry) = some root ∧
      Ran reader "lower_linked" (request src entry) mir ∧
      wire root = some mir ∧ Ran writer "compile" mir file := by
  unfold linked at ok
  split at ok
  · contradiction
  rename_i book hr
  split at ok
  · contradiction
  rename_i root he
  split at ok
  · contradiction
  rename_i mir hm
  split at ok
  case isFalse => contradiction
  rename_i eq
  exact ⟨book,root,mir,hr,he,stage_sound hm,eq_of_beq eq,stage_sound ok⟩

def build (reader : String) (writer : Option String) (src entry : String)
    (contracts : List String) : R (List UInt8) :=
  let compiled := match writer with
    | some w => linked reader w src entry contracts
    | none => stage reader "lower64" (request src entry)
  match compiled with
  | .error e => .error e
  | .ok file =>
    let bytes := file.map UInt8.ofNat
    if bytes.map UInt8.toNat == file then .ok bytes else .error "non-byte output"

theorem build_sound {reader src entry : String} {writer : Option String} {bytes : List UInt8}
    {contracts : List String} (ok : build reader writer src entry contracts = .ok bytes) :
    match writer with
    | some w => linked reader w src entry contracts = .ok (bytes.map UInt8.toNat)
    | none => Ran reader "lower64" (request src entry) (bytes.map UInt8.toNat) := by
  cases writer <;> simp only [build] at ok <;> split at ok <;> try contradiction
  all_goals
    rename_i file compiled
    split at ok
    case isFalse => contradiction
    rename_i eq
    cases ok
    simp only [eq_of_beq eq]
    first | exact compiled | exact stage_sound compiled

/-- Link the executed lower64 reader to the PTX, RTL or ELF writer. Keep both byte
    sequences so the verifier can check the exact intermediate as well. -/
def emit64 (method reader writer src entry : String) (contracts : List String) :
    R (List UInt8 × List UInt8) :=
  match build reader none src entry contracts with
  | .error e => .error e
  | .ok wasm =>
    match stage writer method (wasm.map UInt8.toNat) with
    | .error e => .error e
    | .ok file =>
      let bytes := file.map UInt8.ofNat
      if bytes.map UInt8.toNat == file then .ok (wasm,bytes) else .error "non-byte device output"

theorem emit64_sound {method reader writer src entry : String} {wasm image : List UInt8}
    {contracts : List String} (ok : emit64 method reader writer src entry contracts = .ok (wasm,image)) :
    Ran reader "lower64" (request src entry) (wasm.map UInt8.toNat) ∧
    Ran writer method (wasm.map UInt8.toNat) (image.map UInt8.toNat) := by
  unfold emit64 at ok
  split at ok
  · contradiction
  rename_i module compiled
  split at ok
  · contradiction
  rename_i file emitted
  simp only at ok
  split at ok
  case isFalse => contradiction
  rename_i same
  cases ok
  refine ⟨build_sound compiled,?_⟩
  rw [eq_of_beq same]
  exact stage_sound emitted


abbrev device64 := emit64 "compile"

theorem device64_sound {reader writer src entry : String} {wasm image : List UInt8}
    {contracts : List String} (ok : device64 reader writer src entry contracts = .ok (wasm,image)) :
    Ran reader "lower64" (request src entry) (wasm.map UInt8.toNat) ∧
    Ran writer "compile" (wasm.map UInt8.toNat) (image.map UInt8.toNat) :=
  emit64_sound ok

abbrev gpu := device64

theorem gpu_sound {reader writer src entry : String} {wasm image : List UInt8}
    {contracts : List String} (ok : gpu reader writer src entry contracts = .ok (wasm,image)) :
    Ran reader "lower64" (request src entry) (wasm.map UInt8.toNat) ∧
    Ran writer "compile" (wasm.map UInt8.toNat) (image.map UInt8.toNat) := by
  exact device64_sound ok

/-- Run the SATOR compiler itself on a mutable kernel, independent of
    any seed. Only a lossless conversion to Wasm bytes may leave this stage. -/
def kernel (compiler src entry : String) : R (List UInt8) :=
  match stage compiler "compile" (request src entry) with
  | .error e => .error e
  | .ok file =>
    let bytes := file.map UInt8.ofNat
    if bytes.map UInt8.toNat == file then .ok bytes else .error "non-byte kernel output"

theorem kernel_sound {compiler src entry : String} {bytes : List UInt8}
    (ok : kernel compiler src entry = .ok bytes) :
    Ran compiler "compile" (request src entry) (bytes.map UInt8.toNat) := by
  unfold kernel at ok
  split at ok
  · contradiction
  rename_i file compiled
  simp only at ok
  split at ok
  case isFalse => contradiction
  rename_i exactBytes
  cases ok
  rw [eq_of_beq exactBytes]
  exact stage_sound compiled

theorem kernel_application {compiler src entry : String} {bytes : List UInt8}
    {input output : Data} {count : Nat}
    (compiled : kernel compiler src entry = .ok bytes)
    (review : Invocation.verify src entry (bytes.map UInt8.toNat) input output = .ok count) :
    Ran compiler "compile" (request src entry) (bytes.map UInt8.toNat) ∧
    Invocation.Accepted src entry (bytes.map UInt8.toNat) input output count :=
  ⟨kernel_sound compiled,Invocation.sound review⟩

end Sator.OperaPipeline
