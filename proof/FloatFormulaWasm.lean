import FloatFormula

namespace Sator.FloatSource.Machine.Formula
open Binary64

def Unary.wasm : Unary → Nat
  | .neg => 0x9a
  | .abs => 0x99
  | .sqrt => 0x9f

def emit : Expr → List Ins
  | .leaf a => [a.wasm]
  | .unary o e => emit e ++ [.op o.wasm]
  | .binary o l r => emit l ++ (emit r ++ [.op o.wasm])

/-- The entire incoming stack survives each subtree. In particular,
    computing the right operand cannot destroy the left operand. -/
theorem stack_run (fs : Array Func) (x y : Bits) (e : Expr)
    (st : Stack) (tail : List Ins) (n : Nat) :
    executeFrom fs 512 st (n+cost e) (Chain.locals x y) (emit e ++ tail) =
    executeFrom fs 512 (.double (value x y e) :: st) n (Chain.locals x y) tail := by
  induction e generalizing st tail n with
  | leaf a =>
    rw [executeFrom,executeFrom]
    simp only [emit,List.cons_append,List.nil_append,List.forIn_cons]
    cases a <;> rfl
  | unary o e ih =>
    rw [cost,show n+(cost e+1) = n+1+cost e by omega,emit,List.append_assoc,ih]
    rw [executeFrom,executeFrom]
    simp only [List.cons_append,List.nil_append,List.forIn_cons]
    cases o <;> rfl
  | binary o l r left right =>
    rw [cost,show n+(cost l+cost r+1) = n+1+cost r+cost l by omega,
        emit,List.append_assoc,left,List.append_assoc,right]
    rw [executeFrom,executeFrom]
    simp only [List.cons_append,List.nil_append,List.forIn_cons]
    cases o <;> rfl

def code (p : Plan) := emit p.tree ++ Extrema.publish

theorem code_ok (fs : Array Func) (x y : Bits) (p : Plan) :
    (execute fs 512 2000000 (Chain.locals x y) (code p)).map (fun t => t.2.2) =
      some [.double (observe (value x y p.tree))] := by
  have size := p.size
  obtain ⟨n,h⟩ : ∃ n, 2000000 = n+7+cost p.tree := ⟨1999993-cost p.tree,by omega⟩
  rw [h,execute,code,stack_run]
  have last (z : Bits) :
      executeFrom fs 512 [.double z] (n+7) (Chain.locals x y) Extrema.publish =
      execute fs 512 (n+8) (Chain.locals x y) (.literal (.double z) :: Extrema.publish) := by
    rfl
  rw [last]
  exact Chain.wasm_run fs x y _ [] (n+8) (by simp)

#print axioms code_ok
end Sator.FloatSource.Machine.Formula
