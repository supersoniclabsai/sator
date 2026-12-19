import FloatCircuit

/-! Recreate every emitted Verilog byte. The fixed hardware units must
    come from the reviewer's trusted checkout, never the evidence. -/
namespace Sator.FloatSource.Circuit
open WasmBytes

def row (ins : Instruction) (pc : Nat) : String :=
  let op := ((Gpu.hex64 (bits ins.op)).drop 16).toString
  let arg := ((Gpu.hex64 ins.arg).drop 2).toString
  s!"16'd{pc}: ins=72'h{op}{arg};\n"

def wrapper (name : String) (p : Program) : Data :=
  let header := "module st_" ++ name ++
    "(input wire clk,reset,start,input wire [63:0] arg,output wire [5:0] arg_index,\n" ++
    "output wire done,trap,output wire [63:0] result);\n" ++
    "wire [15:0] pc;\nreg [71:0] ins;\nalways @* case(pc)\n"
  let rom := String.join (p.rom.toList.zipIdx.map fun (ins,i) => row ins i)
  let mask := String.ofList ((List.range 64).reverse.map fun i =>
    if p.params[i]? == some 127 then '1' else '0')
  let footer := "default: ins=0;\nendcase\n" ++
    s!"sator_rtl64 #(.ENTRY({p.entry}),.COUNT({p.params.length}),.WORDS(64'b{mask})) " ++
    "core(clk,reset,start,arg,arg_index,done,trap,result,pc,ins);\nendmodule\n"
  (header ++ rom ++ footer).toUTF8.data.toList.map UInt8.toNat

def check (library : Data) (c : Candidate) (wasm image : Data) : Bool :=
  match build c.entry.decl.name wasm with
  | none => false
  | some p => wrapper c.entry.decl.name p ++ library == image &&
    run p c.args == some (Gpu.raw (Machine.expected c))

def Direct (library : Data) (r : Request) (c : Candidate) (out : String)
    (wasm image : Data) : Prop :=
  Web.Direct r c out wasm ∧ Machine.agrees c wasm ∧ check library c wasm image

theorem sound {r : Request} {c : Candidate} {out : String} {library wasm image : Data}
    (ok : Direct library r c out wasm image) :
    read r.sources r.contracts = .ok c.program ∧
    arguments c.entry r.inputs = some c.args ∧
    Web.image c.program r.name c.id = some wasm ∧
    applyMethod c.program.defs c.entry c.args = .ok c.value ∧
    Machine.runModule wasm r.name c.args = some (Machine.expected c) ∧
    Machine.reported c.entry.decl.ret out = some (Machine.expected c) ∧
    (∀ l ∈ c.program.laws, l.decl.args.map Prod.snd = c.entry.decl.args.map Prod.snd ∧
      applyMethod c.program.defs l c.args = .ok 1) ∧
    ∃ p, build r.name wasm = some p ∧ wrapper r.name p ++ library = image ∧
      run p c.args = some (Gpu.raw (Machine.expected c)) := by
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

#print axioms sound
end Sator.FloatSource.Circuit
