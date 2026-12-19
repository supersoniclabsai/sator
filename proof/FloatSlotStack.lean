import FloatSlotLaw
import FloatX86Primitive

/-! Shared stack invariant for the circuit ROM and grouped x86 code.
    Locals are below the operand stack, whose top is the last element. -/
namespace Sator.FloatSource.Slots
open Machine.Formula Binary64

def raw (x y : Bits) : Cell → Bits
  | .ready e => value x y e
  | _ => 0

def mem (x y : Bits) (cells : Array Cell) : List Expr → Array Bits
  | [] => cells.map (raw x y)
  | e::es => (mem x y cells es).push (value x y e)

theorem mem_size (x y : Bits) (cells : Array Cell) (es : List Expr) :
    (mem x y cells es).size = cells.size + es.length := by
  induction es <;> simp_all [mem,Nat.add_assoc]

theorem mem_read {cells : Array Cell} {i : Nat} {e : Expr}
    (found : cells[i]? = some (.ready e)) (x y : Bits) (es : List Expr) :
    (mem x y cells es)[i]? = some (value x y e) := by
  have lt := (Array.getElem?_eq_some_iff.mp found).choose
  induction es with
  | nil => rw [mem,Array.getElem?_map,found]; rfl
  | cons v es ih =>
    rw [mem,Array.getElem?_push,mem_size,ite_eq_right (by omega)]
    exact ih

structure Target (α : Type) where
  ops : StackOps α
  rd : Nat → α
  wr : Nat → α
  cmp : α
  select : α
  ret : α

def Target.emit {α} (t : Target α) : Cmd → α
  | .load i => t.rd i
  | .store i => t.wr i
  | .lit z => t.ops.read (.literal z)
  | .unary op => t.ops.unary op
  | .binary op => t.ops.binary op

def Target.publish {α} (t : Target α) :=
  [t.wr 2,t.rd 2,t.ops.read (.literal canonical),t.rd 2,t.rd 2,t.cmp,t.select,t.ret]

abbrev Block (α : Type) := List α → Array Bits → Nat → Bits → Prop

structure StackRules {α} (t : Target α) (block : Block α) : Prop where
  basic : Rules t.ops block
  load : ∀ {m : Array Bits} {i : Nat} {v : Bits} {tail n z},
    m[i]? = some v → m.size < 1024 → block tail (m.push v) n z → block (t.rd i::tail) m (n+1) z
  store : ∀ {m : Array Bits} {i : Nat} {v : Bits} {tail n z},
    i < m.size → m.size < 1024 → block tail (m.setIfInBounds i v) n z →
    block (t.wr i::tail) (m.push v) (n+1) z
  literal : ∀ {m : Array Bits} {v : Bits} {tail n z},
    m.size < 1024 → block tail (m.push v) n z →
    block (t.ops.read (.literal v)::tail) m (n+1) z
  final : ∀ (m : Array Bits) (v : Bits) (n : Nat),
    block [t.cmp,t.select,t.ret] ((((m.push v).push canonical).push v).push v) (n+3) (observe v)

variable {α : Type} {t : Target α} {block : Block α}

theorem StackRules.publish (rules : StackRules t block) (m : Array Bits)
    (v : Bits) (n : Nat) (slot : 2 < m.size) (room : m.size ≤ 1019) :
    block t.publish (m.push v) (n+8) (observe v) := by
  have get : (m.setIfInBounds 2 v)[2]? = some v := by simp [slot]
  have size := @Array.size_setIfInBounds _ m 2 v
  unfold Target.publish
  apply rules.store slot (by omega)
  apply rules.load get (by omega)
  apply rules.literal (by simp; omega)
  apply rules.load (v := v)
  · simp only [Array.getElem?_push,Array.size_push,size,show 2 ≠ m.size by omega,
      show 2 ≠ m.size+1 by omega,ite_false,get]
  · simp; omega
  apply rules.load (v := v)
  · simp only [Array.getElem?_push,Array.size_push,size,show 2 ≠ m.size by omega,
      show 2 ≠ m.size+1 by omega,show 2 ≠ m.size+2 by omega,ite_false,get]
  · simp; omega
  exact rules.final _ v n

theorem StackRules.run (rules : StackRules t block) {s : State} {ops : List Cmd} {e : Expr}
    (ok : run ops s = some e) (x y : Bits) (n : Nat)
    (room : s.cells.size + s.stack.length + ops.length ≤ 1019) :
    block (ops.map t.emit ++ t.publish) (mem x y s.cells s.stack)
      (n+8+ops.length) (observe (value x y e)) := by
  induction ops generalizing s with
  | nil =>
    rw [Slots.run] at ok
    split at ok
    · rename_i v last
      split at ok
      · rename_i free
        cases ok
        have slot := (Array.getElem?_eq_some_iff.mp free).choose
        rw [last,mem]
        exact rules.publish _ _ _ (by rw [mem_size]; omega) (by rw [mem_size]; simp; omega)
      contradiction
    contradiction
  | cons c ops ih =>
    rw [Slots.run] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨next,stepped,_,_,rest⟩ := ok
    rw [List.length_cons] at room
    rw [List.map_cons,List.cons_append,List.length_cons,← Nat.add_assoc]
    specialize ih rest
    cases c with
    | load i =>
      rw [step] at stepped
      split at stepped
      · rename_i v found
        cases stepped
        exact rules.load (mem_read found _ _ _) (by rw [mem_size]; omega)
          (ih (by simp only [List.length_cons]; omega))
      contradiction
    | store i =>
      rw [step] at stepped
      split at stepped
      · rename_i v stackEq
        split at stepped
        · rename_i valid
          cases stepped
          have slot := (Array.getElem?_eq_some_iff.mp valid.2).choose
          specialize ih (by simp only [Array.size_setIfInBounds,List.length_nil]; omega)
          rw [mem,Array.map_setIfInBounds] at ih
          rw [stackEq,mem,mem]
          exact rules.store (by rw [Array.size_map]; omega) (by rw [Array.size_map]; omega) ih
        contradiction
      contradiction
    | lit z =>
      cases stepped
      exact rules.literal (by rw [mem_size]; omega) (ih (by simp only [List.length_cons]; omega))
    | unary op =>
      rw [step] at stepped
      split at stepped
      · rename_i v es stackEq
        cases stepped
        rw [stackEq,mem]
        rw [stackEq,List.length_cons] at room
        exact rules.basic.unary op _ _ _ _ _ (ih (by simp only [List.length_cons]; omega))
      contradiction
    | binary op =>
      rw [step] at stepped
      split at stepped
      · rename_i r l es stackEq
        cases stepped
        rw [stackEq,mem,mem]
        rw [stackEq,List.length_cons,List.length_cons] at room
        exact rules.basic.binary op _ _ _ _ _ _ (ih (by simp only [List.length_cons]; omega))
      contradiction

#print axioms StackRules.run
end Sator.FloatSource.Slots
