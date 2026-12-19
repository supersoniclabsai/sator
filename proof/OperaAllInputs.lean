import OperaPortable
import FloatX86Primitive

/-! Compose independent receipts for one original source, one Wasm and
    three device outputs. The same portable OPERA module must reproduce
    all four outputs. Quantification is over the selected entry only. -/
namespace Sator.OperaPipeline.Portable
open FloatSource Binary64 WasmBytes KernelSource.Web.Machine.Compilation

def Written (t : Target) (compiler : String) (seed : Data) (src entry : String)
    (wasm bytes : Data) : Prop :=
  Generates compiler seed src (tag t ++ "64:" ++ entry) bytes ∧
  Trace.Observed compiler seed src (tag t ++ "64:" ++ entry) bytes (fpPlanFor t src entry wasm bytes)

def Agreement (src entry : String) (wasm elf ptx rom library : Data) : Prop :=
  ∃ book id f o p g, read [src] [] = .ok book ∧ book.defs[id]? = some f ∧
    f.decl.name = entry ∧ f.decl.ret = 64 ∧ Web.image book entry id = some wasm ∧
    (∃ a b, f.decl.args = [(a,64),(b,64)] ∧ a ≠ b ∧
      f.body = .ret (Machine.Primitive.expression o a b)) ∧
    Circuit.build entry wasm = some p ∧ Native.file p = some elf ∧
    Circuit.wrapper entry p ++ library = rom ++ library ∧
    Gpu.schedule entry wasm = some g ∧ Gpu.file entry g = some ptx ∧
    ∀ x y : Bits,
      let args := [x.toNat,y.toNat]
      let value := Machine.Primitive.eval o x y
      let result := observe value
      applyMethod book.defs f args = .ok value.toNat ∧
      Machine.runModule wasm entry args = some (.double result) ∧
      X64.run elf args = some result ∧ Gpu.run g args = some result ∧
      Circuit.run p args = some result ∧
      ∀ count lane data old, lane < count → data lane = x → data (count + lane) = y →
        Gpu.laneResult entry wasm ptx count data old lane = some result

theorem agreement {src entry : String} {wasm elf ptx rom library : Data}
    (cpu : X64.Primitive.check [src] entry wasm elf)
    (gpu : Gpu.Primitive.check [src] entry wasm ptx)
    (rtl : Circuit.Primitive.check library [src] entry wasm (rom ++ library)) :
    Agreement src entry wasm elf ptx rom library := by
  obtain ⟨book,id,f,o,p,source,root,named,ret,bytes,expr,plan,image,native⟩ :=
    X64.Primitive.sound cpu
  obtain ⟨_,_,_,op,g,_,_,_,_,_,_,sched,text,regs,batch⟩ := Gpu.Primitive.sound gpu
  obtain ⟨_,_,_,_,other,_,_,_,_,_,_,built,wrapper,_⟩ := Circuit.Primitive.sound rtl
  have same : other = p := Option.some.inj (built.symm.trans plan)
  subst other
  refine ⟨book,id,f,o,p,g,source,root,named,ret,bytes,expr,plan,image,wrapper,sched,text,?_⟩
  intro x y
  obtain ⟨value,web,hardware,linux⟩ := native x y
  obtain ⟨_,web',lane⟩ := regs x y
  have eq := Machine.Value.double.inj (Option.some.inj (web'.symm.trans web))
  refine ⟨value,web,linux,lane.trans (congrArg some eq),hardware,?_⟩
  intro count i data old active a b
  rw [batch]
  simp only [active,ite_true,a,b,eq]

theorem all_inputs {compiler src entry : String} {seed wasm elf ptx rom library : Data}
    (web : Trace.inspect compiler seed src ("binary64:" ++ entry) wasm
      [("lower64",KernelSource.Web.Machine.request src entry,wasm)] = .ok ())
    (host : fpDevice .elf compiler seed src entry wasm elf = .ok ())
    (device : fpDevice .ptx compiler seed src entry wasm ptx = .ok ())
    (board : fpDevice .rtl compiler seed src entry wasm rom = .ok ())
    (cpu : X64.Primitive.check [src] entry wasm elf)
    (gpu : Gpu.Primitive.check [src] entry wasm ptx)
    (rtl : Circuit.Primitive.check library [src] entry wasm (rom ++ library)) :
    Generates compiler seed src ("binary64:" ++ entry) wasm ∧
    Trace.Observed compiler seed src ("binary64:" ++ entry) wasm
      [("lower64",KernelSource.Web.Machine.request src entry,wasm)] ∧
    Written .elf compiler seed src entry wasm elf ∧
    Written .ptx compiler seed src entry wasm ptx ∧
    Written .rtl compiler seed src entry wasm rom ∧
    Agreement src entry wasm elf ptx rom library := by
  obtain ⟨app,h,seen,x⟩ := fp_device web host
  obtain ⟨_,d,_,y⟩ := fp_device web device
  obtain ⟨_,b,_,z⟩ := fp_device web board
  exact ⟨app,seen,⟨h,x⟩,⟨d,y⟩,⟨b,z⟩,agreement cpu gpu rtl⟩

#print axioms agreement
#print axioms all_inputs
end Sator.OperaPipeline.Portable
