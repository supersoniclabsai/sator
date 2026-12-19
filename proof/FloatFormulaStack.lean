import FloatFormula

/-! The grouped x86 instructions and the circuit ROM have different step
    relations but the same stack layout. Share the induction, including
    the 1024-word bound. Each target must prove its three local rules. -/
namespace Sator.FloatSource.Machine.Formula
open Binary64

structure StackOps (α : Type) where
  read : Chain.Arg → α
  unary : Unary → α
  binary : Chain.Binary → α

def StackOps.emit {α} (ops : StackOps α) : Expr → List α
  | .leaf a => [ops.read a]
  | .unary o e => ops.emit e ++ [ops.unary o]
  | .binary o l r => ops.emit l ++ (ops.emit r ++ [ops.binary o])

structure Rules {α} (ops : StackOps α) (block : List α → Array Bits → Nat → Bits → Prop) : Prop where
  read : ∀ (a : Chain.Arg) (x y : Bits) (mem : Array Bits) (tail : List α) (n : Nat) (z : Bits),
    mem[0]? = some x → mem[1]? = some y → mem.size < 1024 →
    block tail (mem.push (a.value x y)) n z → block (ops.read a :: tail) mem (n+1) z
  unary : ∀ (o : Unary) (x : Bits) (mem : Array Bits) (tail : List α) (n : Nat) (z : Bits),
    block tail (mem.push (o.apply x)) n z → block (ops.unary o :: tail) (mem.push x) (n+1) z
  binary : ∀ (o : Chain.Binary) (x y : Bits) (mem : Array Bits) (tail : List α) (n : Nat) (z : Bits),
    block tail (mem.push (o.apply x y)) n z →
    block (ops.binary o :: tail) ((mem.push x).push y) (n+1) z

theorem Rules.run {α} {ops : StackOps α} {block : List α → Array Bits → Nat → Bits → Prop}
    (rules : Rules ops block) (e : Expr) (x y : Bits) (mem : Array Bits) (tail : List α)
    (n : Nat) (z : Bits) (hx : mem[0]? = some x) (hy : mem[1]? = some y)
    (room : mem.size + cost e ≤ 1024)
    (after : block tail (mem.push (value x y e)) n z) :
    block (ops.emit e ++ tail) mem (n+cost e) z := by
  induction e generalizing mem tail n with
  | leaf a =>
    rw [cost] at room
    exact rules.read a x y mem tail n z hx hy room after
  | unary o e ih =>
    rw [cost] at room
    rw [cost,show n+(cost e+1) = n+1+cost e by omega,StackOps.emit,List.append_assoc]
    exact ih _ _ _ hx hy (by omega) (rules.unary o _ _ _ _ _ after)
  | binary o l r left right =>
    rw [cost] at room
    rw [cost,show n+(cost l+cost r+1) = n+1+cost r+cost l by omega,
        StackOps.emit,List.append_assoc,List.append_assoc]
    have size := (Array.getElem?_eq_some_iff.mp hy).choose
    apply left _ _ _ hx hy (by omega)
    apply right
    · simp only [Array.getElem?_push,show 0 ≠ mem.size by omega,ite_false,hx]
    · simp only [Array.getElem?_push,show 1 ≠ mem.size by omega,ite_false,hy]
    · rw [Array.size_push]; omega
    exact rules.binary o _ _ _ _ _ _ after

#print axioms Rules.run
end Sator.FloatSource.Machine.Formula
