import FloatSlotStack

namespace Sator.FloatSource.Slots
open Binary64 Machine.Formula

def body {α} (t : Target α) (ops : List Cmd) := ops.map t.emit ++ t.publish

theorem start_ok (n : Nat) (x y : Bits) :
    mem x y (start n).cells (start n).stack = #[x,y] ++ Array.replicate (4+n) 0 := by
  apply Array.toList_inj.mp
  simp [start,mem,raw,value,Machine.Chain.Arg.value,show 4+n = n+1+1+1+1 by omega,List.replicate_succ]

theorem StackRules.program {α} {t : Target α} {block : Block α} (rules : StackRules t block)
    {n : Nat} {ops : List Cmd} {e : Expr} (bound : n ≤ 95) (size : ops.length ≤ 512)
    (ran : Slots.run ops (start n) = some e) (x y : Bits) :
    block (body t ops) (#[x,y] ++ Array.replicate (4+n) 0)
      1999999 (observe (value x y e)) := by
  have room : (start n).cells.size + (start n).stack.length + ops.length ≤ 1019 := by
    simp [start]; omega
  have h := rules.run ran x y (1999991-ops.length) room
  rw [start_ok,show 1999991-ops.length+8+ops.length = 1999999 by omega] at h
  exact h

end Sator.FloatSource.Slots

namespace Sator.FloatSource.Circuit.Local
open Slots Primitive Binary64 Machine.Formula

def target : Slots.Target Instruction :=
  ⟨formulaOps,rd,wr,op 0x61,op 0x1b,op 11⟩

theorem rules : StackRules target block where
  basic := formulaRules
  load := by
    intro m i v tail n z get room later
    refine more _ ?_ later
    have small : i < 2^64 := by
      have := (Array.getElem?_eq_some_iff.mp get).choose
      omega
    intro pc
    simp [target,rd,issue,bits,Nat.mod_eq_of_lt small,guard,room,get]
  store := by
    intro m i v tail n z slot room later
    refine more _ ?_ later
    have small : i < 2^64 := by omega
    intro pc
    simp [target,wr,issue,bits,Nat.mod_eq_of_lt small,guard,slot]
  literal := by
    intro m v tail n z room later
    refine more _ ?_ later
    intro pc
    simp [target,formulaOps,chainInput,issue,guard,room]
  final m v n := by
    refine more (((m.push v).push canonical).push (Gpu.flag (Soft64.equal v v))) ?_ ?_
    · intro pc
      simp [target,op,issue,Gpu.decodeOp,Gpu.Alu.arity,Gpu.Alu.eval,guard,
        Array.extract_push,Array.getElem?_push,show ¬ m.size + 1 ≤ m.size by omega]
    refine more (m.push (Gpu.Primitive.finish v)) ?_ ?_
    · intro pc
      simp [target,op,issue,Gpu.decodeOp,Gpu.Alu.arity,Gpu.Alu.eval,guard,
        Array.extract_push,Array.getElem?_push,Gpu.Primitive.finish,
        show m.size ≠ m.size + 1 + 1 by omega]
    intro rom pc h
    simp only [window,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [execute, Circuit.step]
    simp [h.1,target,op,issue,Gpu.Primitive.finish_eq]

#print axioms rules
end Sator.FloatSource.Circuit.Local

namespace Sator.FloatSource.X64.Local
open Slots Primitive Binary64 Machine.Formula

def target : Slots.Target Group :=
  ⟨formulaOps,rd,wr,.ucomisd false 0x94 0x9b 0x20,.cmov,.ret⟩

theorem rules : StackRules target block where
  basic := formulaRules
  load := by
    intro m i v tail n z get room later
    refine more _ ?_ later
    intro ip
    simp [target,rd,step,guard,room,get]
  store := by
    intro m i v tail n z slot room later
    refine more _ ?_ later
    intro ip
    simp [target,wr,step,guard,slot]
  literal := by
    intro m v tail n z room later
    refine more _ ?_ later
    intro ip
    simp [target,formulaOps,chainInput,step,guard,room]
  final m v n := by
    refine more (((m.push v).push canonical).push (Gpu.flag (Soft64.equal v v))) ?_ ?_
    · intro ip
      have cmp : compareDouble v v 0x94 0x9b 0x20 = some (Gpu.flag (Soft64.equal v v)) :=
        comparisons v v 0 .feq (by simp)
      simp [target,step,cmp]
    refine more (m.push (Gpu.Primitive.finish v)) ?_ ?_
    · intro ip
      simp [target,step,guard,Gpu.Primitive.finish]
      split <;> simp [Array.getElem?_push,show m.size ≠ m.size + 1 + 1 by omega]
      rw [Array.getElem_push_lt (by simp)]
      simpa only [Array.size_push] using congrArg (fun u => m.push u) (@Array.getElem_push_eq _ (m.push v) canonical)
    intro code ip h
    simp only [window,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [execute]
    have ret (w : Bits) : X64.step .ret ⟨ip,0,m.push w,[]⟩ = some (.inl w) := by
      simp only [X64.step,Array.back?_push,Array.extract_empty_of_stop_le_start (Nat.le_refl 0)]
      rfl
    simp only [h.1,target,Option.bind_eq_bind,Option.bind_some,ret,Gpu.Primitive.finish_eq]
    rfl

#print axioms rules
end Sator.FloatSource.X64.Local
