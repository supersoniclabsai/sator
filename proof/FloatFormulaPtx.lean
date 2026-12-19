import FloatFormula
import FloatPtx

namespace Sator.FloatSource.Gpu.Formula
open Binary64 Machine.Formula

def input (base : Nat) : Machine.Chain.Arg → Step
  | .first => .read base 0
  | .second => .read base 1
  | .literal v => .literal base (.double v)

def unary : Unary → Alu
  | .neg => .neg
  | .abs => .abs
  | .sqrt => .sqrt

def binary : Machine.Chain.Binary → Alu
  | .add => .fadd
  | .sub => .fsub
  | .mul => .fmul
  | .div => .fdiv

def emitAt (base : Nat) : Expr → List Step
  | .leaf a => [input base a]
  | .unary o e => emitAt base e ++ [.compute (unary o) base]
  | .binary o l r => emitAt base l ++ (emitAt (base+1) r ++ [.compute (binary o) base])

def state (x y : Bits) (regs : Array Bits) : Frame := ⟨#[x,y,0,0,0,0],regs⟩

theorem compute (p : Program) (x y z : Bits) (s : Array Bits) (base n : Nat)
    (o : Alu) (tail : List Step)
    (h : o.eval (s[base]?.getD 0) (s[base+1]?.getD 0) (s[base+2]?.getD 0) = some z) :
    execute p 512 (n+1) (state x y s) (.compute o base :: tail) =
    execute p 512 n (state x y (s.setIfInBounds base z)) tail := by
  conv => lhs; rw [execute,List.forIn_cons]; simp only [state,h]
  conv => rhs; rw [execute]
  rfl

theorem store (s : Array Bits) (base : Nat) (z : Bits) (h : base < s.size) :
    (s.setIfInBounds base z).size = s.size ∧
    (∀ i, i < base → (s.setIfInBounds base z)[i]? = s[i]?) ∧
    (s.setIfInBounds base z)[base]? = some z := by
  refine ⟨Array.size_setIfInBounds,?_,by simp [h]⟩
  intro i hi
  simp [show base ≠ i by omega]

/-- Lower numbered registers retain all pending left operands.
    Scratch registers above the result are unconstrained. -/
theorem registers (p : Program) (x y : Bits) (e : Expr) (base : Nat)
    (s : Array Bits) (room : base + cost e ≤ s.size) (tail : List Step) (n : Nat) :
    ∃ t : Array Bits, t.size = s.size ∧ (∀ i, i < base → t[i]? = s[i]?) ∧
      t[base]? = some (value x y e) ∧
      execute p 512 (n+cost e) (state x y s) (emitAt base e ++ tail) =
      execute p 512 n (state x y t) tail := by
  induction e generalizing base s tail n with
  | leaf a =>
    rw [cost] at room
    obtain ⟨size,keep,out⟩ := store s base (a.value x y) room
    refine ⟨_,size,keep,out,?_⟩
    rw [execute,execute]
    simp only [emitAt,List.cons_append,List.nil_append,List.forIn_cons]
    cases a <;> rfl
  | unary o e ih =>
    rw [cost] at room
    obtain ⟨t,size,keep,out,ran⟩ := ih base s (by omega) (.compute (unary o) base :: tail) (n+1)
    obtain ⟨sz,prior,result⟩ := store t base (o.apply (value x y e)) (by omega)
    refine ⟨_,sz.trans size,fun i h => (prior i h).trans (keep i h),result,?_⟩
    rw [cost,show n+(cost e+1) = n+1+cost e by omega,emitAt,List.append_assoc,
        List.cons_append,List.nil_append,ran]
    apply compute
    rw [out]
    cases o <;> rfl
  | binary o l r left right =>
    rw [cost] at room
    let last := Step.compute (binary o) base :: tail
    obtain ⟨u,su,ku,ou,ru⟩ := left base s (by omega) (emitAt (base+1) r ++ last) (n+1+cost r)
    obtain ⟨v,sv,kv,ov,rv⟩ := right (base+1) u (by omega) last (n+1)
    obtain ⟨sz,prior,result⟩ := store v base (o.apply (value x y l) (value x y r)) (by omega)
    refine ⟨_,sz.trans (sv.trans su),fun i h =>
      (prior i h).trans ((kv i (by omega)).trans (ku i h)),result,?_⟩
    rw [cost,show n+(cost l+cost r+1) = n+1+cost r+cost l by omega,
        emitAt,List.append_assoc,List.append_assoc,List.cons_append,List.nil_append,ru,rv]
    apply compute
    rw [kv base (by omega),ou,ov]
    cases o <;> rfl

#print axioms registers
end Sator.FloatSource.Gpu.Formula
