import OperaTrace
import FloatPrimitive

/-! The compiler invocation and universal arithmetic verdict share one
    source snapshot and the same application bytes. No floating point
    arguments or observations are used as evidence. -/
namespace Sator.OperaPipeline
open KernelSource.Web.Machine.Compilation FloatSource

theorem all_inputs {compiler reader src entry : String} {seed : WasmBytes.Data}
    {bytes : List UInt8}
    (unified : Trace.inspect compiler seed src ("binary64:" ++ entry) (bytes.map UInt8.toNat)
      [("lower64",KernelSource.Web.Machine.request src entry,bytes.map UInt8.toNat)] = .ok ())
    (built : build reader none src entry [] = .ok bytes)
    (checked : Machine.Primitive.check [src] entry (bytes.map UInt8.toNat)) :
    Generates compiler seed src ("binary64:" ++ entry) (bytes.map UInt8.toNat) ∧
    Trace.Observed compiler seed src ("binary64:" ++ entry) (bytes.map UInt8.toNat)
      [("lower64",KernelSource.Web.Machine.request src entry,bytes.map UInt8.toNat)] ∧
    Ran reader "lower64" (KernelSource.Web.Machine.request src entry) (bytes.map UInt8.toNat) ∧
    ∃ p id f op, read [src] [] = .ok p ∧ p.defs[id]? = some f ∧ f.decl.name = entry ∧
      f.decl.ret = 64 ∧ Web.image p entry id = some (bytes.map UInt8.toNat) ∧
      (∃ a b, f.decl.args = [(a,64),(b,64)] ∧ a ≠ b ∧
        f.body = .ret (Machine.Primitive.expression op a b)) ∧
      ∀ x y : Binary64.Bits,
        applyMethod p.defs f [x.toNat,y.toNat] = .ok (Machine.Primitive.eval op x y).toNat ∧
        Machine.runModule (bytes.map UInt8.toNat) entry [x.toNat,y.toNat] =
          some (.double (Binary64.observe (Machine.Primitive.eval op x y))) :=
  ⟨(Trace.sound unified).1,(Trace.sound unified).2,build_sound built,Machine.Primitive.sound checked⟩

#print axioms all_inputs
end Sator.OperaPipeline
