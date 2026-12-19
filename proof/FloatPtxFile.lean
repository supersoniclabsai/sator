import FloatPtx

/-! A canonical PTX spelling for the register schedule. Review the entire
    file, including forward declarations, parameter widths and epilogue. -/
namespace Sator.FloatSource.Gpu
open WasmBytes Binary64

def hex64 (n : Bits) : String :=
  "0x" ++ String.ofList ((List.range 16).reverse.map fun i =>
    let d := (n.toNat / 16^i) % 16
    Char.ofNat (if d < 10 then d+48 else d+87))

def literal : Machine.Value → String
  | .double v => hex64 v
  | v => toString (raw v).toNat

def Alu.line (d : Nat) (op : Alu) : String :=
  let a := "%s" ++ toString d
  let b := "%s" ++ toString (d+1)
  let c := "%s" ++ toString (d+2)
  let unary := fun (name : String) => s!"{name} {a}, {a};\n"
  let binary := fun (name : String) => s!"{name} {a}, {a}, {b};\n"
  let compare := fun (name : String) => s!"setp.{name} %p, {a}, {b};\nselp.b64 {a}, 1, 0, %p;\n"
  let shift := fun (name : String) =>
    s!"cvt.u32.u64 %u, {b};\nand.b32 %u, %u, 63;\n{name} {a}, {a}, %u;\n"
  let small := fun (name : String) (test : Bool) =>
    s!"cvt.u32.u64 %u, {a};\ncvt.u32.u64 %v, {b};\n" ++
    (if test then "setp.eq.u32 %p, %v, 0;\n@%p trap;\n" else "") ++
    (match op with
     | .shl32 | .shr32 => "and.b32 %v, %v, 31;\n"
     | _ => "") ++
    s!"{name} %u, %u, %v;\ncvt.u64.u32 {a}, %u;\n"
  match op with
  | .trap => "trap;\n"
  | .identity => ""
  | .choose => s!"setp.ne.u64 %p, {c}, 0;\nselp.b64 {a}, {a}, {b}, %p;\n"
  | .eqz => s!"setp.eq.u64 %p, {a}, 0;\nselp.b64 {a}, 1, 0, %p;\n"
  | .abs => unary "abs.f64" | .neg => unary "neg.f64" | .sqrt => unary "sqrt.rn.f64"
  | .narrow => s!"and.b64 {a}, {a}, 4294967295;\n"
  | .widen => unary "cvt.rn.f64.u64"
  | .truncate =>
    s!"setp.gt.f64 %p, {a}, 0d0000000000000000;\nselp.b64 {a}, {a}, 0, %p;\n" ++
    s!"min.f64 {a}, {a}, 0d41efffffffe00000;\ncvt.rzi.u64.f64 {a}, {a};\n"
  | .eq => compare "eq.u64" | .ne => compare "ne.u64" | .lt => compare "lt.u64"
  | .gt => compare "gt.u64" | .le => compare "le.u64" | .ge => compare "ge.u64"
  | .feq => compare "eq.f64" | .fne => compare "neu.f64" | .flt => compare "lt.f64"
  | .fgt => compare "gt.f64" | .fle => compare "le.f64" | .fge => compare "ge.f64"
  | .add => small "add.u32" false | .sub => small "sub.u32" false
  | .mul => small "mul.lo.u32" false | .div => small "div.u32" true
  | .rem => small "rem.u32" true | .band => small "and.b32" false
  | .bor => small "or.b32" false | .bxor => small "xor.b32" false
  | .shl32 => small "shl.b32" false | .shr32 => small "shr.u32" false
  | .merge => binary "or.b64" | .shl => shift "shl.b64" | .shr => shift "shr.u64"
  | .fadd => binary "add.rn.f64" | .fsub => binary "sub.rn.f64"
  | .fmul => binary "mul.rn.f64" | .fdiv => binary "div.rn.f64"

def call (base id n : Nat) : String :=
  let args := String.intercalate "," ((List.range n).map fun i => s!"%s{base+i}")
  s!"call (%rv), f{id}, ({args});\n"

-- Accumulate flat instruction streams in tail position. Only nested
-- branches, already depth-limited by lower, need recursive descent.
def lines : List Step → String → String
  | [], acc => acc
  | step::rest, acc =>
    let line := match step with
    | .literal d v => s!"mov.b64 %s{d}, {literal v};\n"
    | .read d i => s!"mov.b64 %s{d}, %l{i};\n"
    | .write i src => s!"mov.b64 %l{i}, %s{src};\n"
    | .compute op d => op.line d
    | .call base id n => call base id n ++ s!"mov.b64 %s{base}, %rv;\n"
    | .branch test label yes no =>
      s!"setp.eq.u64 %p, %s{test}, 0;\n@%p bra N{label};\n" ++ lines yes "" ++
      s!"bra E{label};\nN{label}:\n" ++ lines no "" ++ s!"E{label}:\n"
    lines rest (acc ++ line)

def signature (m : Method) (id : Nat) : String :=
  let args := String.intercalate "," ((List.range m.args.length).map fun i => s!".reg .b64 %a{i}")
  s!".func (.reg .b64 %r) f{id}({args})"

def registers := ".reg .b64 %s<256>, %rv;\n"

def function (m : Method) (id : Nat) : String :=
  let init := String.join ((List.range m.locals).map fun i =>
    let value := if i < m.args.length then s!"%a{i}" else "0"
    s!"mov.b64 %l{i}, {value};\n")
  signature m id ++ "{\n" ++ registers ++ s!".reg .b64 %l<{m.locals}>;\n" ++
    ".reg .b32 %u, %v;\n.reg .pred %p;\n" ++ init ++ lines m.code "" ++ "mov.b64 %r, %s0;\nret;\n}\n"

def load (tag i : Nat) : String :=
  s!"mad.wide.u32 %addr, %n, {8*i}, %base;\nld.global.b64 %s{i}, [%addr];\n" ++
    if tag == 127 then s!"setp.gt.u64 %p, %s{i}, 4294967295;\n@%p trap;\n" else ""

def file (name : String) (p : Program) : Option Data := do
  let f ← p.methods[p.entry]?
  let fs := p.methods.toList.zipIdx
  let decls := String.join (fs.map fun (m,id) => signature m id ++ ";\n")
  let bodies := String.join (fs.map fun (m,id) => function m id)
  let setup := ".version 7.0\n.target sm_70\n.address_size 64\n" ++ decls ++ bodies ++
    ".visible .entry st_" ++ name ++ "(.param .u64 inputs,.param .u64 outputs,.param .u32 count){\n" ++
    registers ++ ".reg .b64 %i, %addr, %size, %base;\n.reg .b32 %n, %t, %w, %b;\n.reg .pred %p;\n" ++
    "ld.param.u32 %n, [count];\nmov.u32 %t, %tid.x;\nmov.u32 %b, %ctaid.x;\nmov.u32 %w, %ntid.x;\n" ++
    "cvt.u64.u32 %i, %t;\nmad.wide.u32 %i, %b, %w, %i;\ncvt.u64.u32 %size, %n;\n" ++
    "setp.ge.u64 %p, %i, %size;\n@%p ret;\ncvt.u32.u64 %t, %i;\n" ++
    "ld.param.u64 %base, [inputs];\nmad.wide.u32 %base, %t, 8, %base;\n"
  let args := String.join (f.args.zipIdx.map fun (tag,i) => load tag i)
  let tail := "ld.param.u64 %base, [outputs];\nmad.wide.u32 %addr, %t, 8, %base;\n" ++
    "st.global.b64 [%addr], %rv;\nret;\n}\n"
  return (setup ++ args ++ call 0 p.entry f.args.length ++ tail).toUTF8.data.toList.map UInt8.toNat

def schedule (name : String) (wasm : Data) : Option Program := do
  guard (wasm.length ≤ 131072 && name.utf8ByteSize ≤ 128)
  translate (← Machine.decodeModule name wasm)

def check (c : Candidate) (wasm image : Data) : Bool :=
  match schedule c.entry.decl.name wasm with
  | none => false
  | some p => file c.entry.decl.name p == some image && run p c.args == some (raw (Machine.expected c))

def Direct (r : Request) (c : Candidate) (out : String) (wasm image : Data) : Prop :=
  Web.Direct r c out wasm ∧ Machine.agrees c wasm ∧ check c wasm image

theorem sound {r : Request} {c : Candidate} {out : String} {wasm image : Data}
    (ok : Direct r c out wasm image) :
    read r.sources r.contracts = .ok c.program ∧
    arguments c.entry r.inputs = some c.args ∧
    Web.image c.program r.name c.id = some wasm ∧
    applyMethod c.program.defs c.entry c.args = .ok c.value ∧
    Machine.runModule wasm r.name c.args = some (Machine.expected c) ∧
    Machine.reported c.entry.decl.ret out = some (Machine.expected c) ∧
    (∀ l ∈ c.program.laws, l.decl.args.map Prod.snd = c.entry.decl.args.map Prod.snd ∧
      applyMethod c.program.defs l c.args = .ok 1) ∧
    ∃ p, schedule r.name wasm = some p ∧ file r.name p = some image ∧
      run p c.args = some (raw (Machine.expected c)) := by
  obtain ⟨source,vm,gate⟩ := ok
  obtain ⟨src,args,web,value,wasmResult,reported,laws⟩ := Machine.run_sound source vm
  refine ⟨src,args,web,value,wasmResult,reported,laws,?_⟩
  unfold check at gate
  rw [source.2.1] at gate
  split at gate
  · contradiction
  rename_i p plan
  simp only [Bool.and_eq_true,beq_iff_eq] at gate
  exact ⟨p,plan,gate⟩

end Sator.FloatSource.Gpu
#print axioms Sator.FloatSource.Gpu.sound
