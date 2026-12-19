import KernelMachine

/-! Decode the canonical mutable kernel instruction stream. The caller
    must first validate the complete image, including type erasure, Bool
    prologues, runtime routines, lengths and entry selection. -/
namespace Sator.KernelSource.Web.Machine
open WasmBytes

def callOp : Nat → Inst
  | 0 => .address
  | 1 => .alloc
  | i+2 => .call i

def readOp : Data → Option (Inst × Data)
  | [] => none
  | 0x41::xs => (readS xs).map fun (n,t) => (.const (BitVec.ofInt 32 n).toNat,t)
  | 0x20::xs => (readU xs).map fun (i,t) => (.get i,t)
  | 0x21::xs => (readU xs).map fun (i,t) => (.set i,t)
  | 0x10::xs => (readU xs).map fun (i,t) => (callOp i,t)
  | 0x6e::xs => some (.div,xs)
  | 0x70::xs => some (.rem,xs)
  | 0x74::xs => some (.shl,xs)
  | 0x76::xs => some (.shr,xs)
  | 0x45::xs => some (.eqz,xs)
  | 0x28::2::0::xs => some (.load,xs)
  | 0x36::2::0::xs => some (.store,xs)
  | 4::0x7f::xs => some (.cond true,xs)
  | 4::0x40::xs => some (.cond false,xs)
  | 5::xs => some (.otherwise,xs)
  | 11::xs => some (.finish,xs)
  | 2::0x40::3::0x40::xs => some (.loopStart,xs)
  | 0x0d::1::xs => some (.exitIf,xs)
  | 0x0c::0::11::11::xs => some (.repeatLoop,xs)
  | 0x1a::xs => some (.drop,xs)
  | 0x0f::xs => some (.ret,xs)
  | b::xs => (Wasm.operation b).map fun op => (.alu op,xs)

def fitsOp : Inst → Prop
  | .const n | .get n | .set n => n < 2^32
  | .call i => i+2 < 2^32
  | _ => True

theorem op_inverse (op : Inst) (tail : Data) (fits : fitsOp op) :
    readOp (bytes op ++ tail) = some (op,tail) := by
  cases op with
  | const n =>
    change n < 2^32 at fits
    simp only [bytes,encode,List.cons_append,readOp,sint_inverse,Option.map_some,
      BitVec.ofInt_toInt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
  | get i | set i =>
    change i < 2^32 at fits
    simp [bytes,encode,readOp,uint_inverse _ _ fits]
  | call i =>
    change i+2 < 2^32 at fits
    simp [bytes,readOp,uint_inverse _ _ fits,callOp]
  | alu op => cases op <;> rfl
  | cond v => cases v <;> rfl
  | _ => rfl

def readCode : Nat → Data → Option (Code × Data)
  | 0, xs => some ([],xs)
  | n+1, xs => do
    let (op,rest) ← readOp xs
    let (more,tail) ← readCode n rest
    return (op::more,tail)

theorem code_inverse (ops : Code) (tail : Data) (fits : ∀ op ∈ ops, fitsOp op) :
    readCode ops.length (ops.flatMap bytes ++ tail) = some (ops,tail) := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.mem_cons] at fits
    rw [List.length_cons,List.flatMap_cons,List.append_assoc,readCode,
        op_inverse _ _ (fits op (.inl rfl))]
    simp [ih (fun x hx => fits x (.inr hx))]

/-- Parameters and the return type are supplied by the independent source
    reader. Recover the local count and every operation from the code section. -/
def readBody (source : Method) (data : Data) : Option Method := do
  let 1::xs := data | none
  let (count,0x7f::xs) ← readU xs | none
  let prologue := source.params.zipIdx.flatMap fun (t,i) =>
    if t == .bit then guardBytes i else []
  let code ← consume prologue xs
  guard (source.code.length ≤ 4096)
  let (ops,tail) ← readCode source.code.length code
  guard (tail == if source.result == .unit then [11] else [0,11])
  return ⟨source.params,source.result,count,ops⟩

def decodeImage (methods : List Method) (file : Data) : Option (List Method) := do
  let mut xs ← consume header file
  for tag in [1,3,5,6,7] do
    let (_,rest) ← readSegment tag xs
    xs := rest
  let (code,[]) ← readSegment 10 xs | none
  let (count,code) ← readU code
  guard (count == methods.length + 2)
  let mut bodies ← consume (checkedAddress ++ allocate) code
  let mut out := #[]
  for source in methods do
    let (data,rest) ← readSize bodies
    out := out.push (← readBody source data)
    bodies := rest
  guard bodies.isEmpty
  return out.toList

end Sator.KernelSource.Web.Machine
