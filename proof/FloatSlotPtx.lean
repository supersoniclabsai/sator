import FloatSlotStack
import FloatPtxPrimitive

/-! The active part of the PTX register file holds the symbolic stack
    in reverse order. Writes to locals leave all registers intact. -/
namespace Sator.FloatSource.Gpu.Local
open Binary64 Machine.Formula
open Slots (Cmd)

def height (k : Nat) : Cmd → Nat
  | .load _ | .lit _ => k+1
  | .store _ | .binary _ => k-1
  | .unary _ => k

def fits : Nat → List Cmd → Bool
  | k,[] => decide (k ≤ 256)
  | k,c::cs => decide (k ≤ 256) && fits (height k c) cs

def instr (k : Nat) : Cmd → Step
  | .load i => .read k i
  | .store i => .write i (k-1)
  | .lit v => .literal k (.double v)
  | .unary o => .compute (Formula.unary o) (k-1)
  | .binary o => .compute (Formula.binary o) (k-2)

def emit : Nat → List Cmd → List Step
  | _,[] => Primitive.publish
  | k,c::cs => instr k c :: emit (height k c) cs

def holds (x y : Bits) (r : Array Bits) : List Expr → Prop
  | [] => True
  | e::es => r[es.length]? = some (value x y e) ∧ holds x y r es

theorem preserve {x y z : Bits} {r : Array Bits} {es : List Expr} {i : Nat}
    (h : holds x y r es) (le : es.length ≤ i) :
    holds x y (r.setIfInBounds i z) es := by
  induction es with
  | nil => trivial
  | cons v vs ih =>
    rw [List.length_cons] at le
    rw [holds] at h ⊢
    exact ⟨by simpa only [Array.getElem?_setIfInBounds_ne (show i ≠ vs.length by omega)] using h.1,
      ih h.2 (by omega)⟩

theorem push {x y : Bits} {r : Array Bits} {es : List Expr}
    (h : holds x y r es) (e : Expr) (lt : es.length < r.size) :
    holds x y (r.setIfInBounds es.length (value x y e)) (e::es) := by
  exact ⟨by simp [lt],preserve h (by omega)⟩

theorem publish (p : Program) (fuel : Nat) (ls r : Array Bits) (a : Bits)
    (slot : 2 < ls.size) (room : r.size = 256) (get : r[0]? = some a) :
    (execute p 512 (fuel+7) ⟨ls,r⟩ Primitive.publish).bind (fun t => t.2.regs[0]?) =
      some (observe a) := by
  rcases ls with ⟨_ | ⟨x,_ | ⟨y,_ | ⟨u,t⟩⟩⟩⟩ <;> try contradiction
  rcases r with ⟨_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,s⟩⟩⟩⟩⟩⟩ <;> try simp at room
  change some b = some a at get
  cases get
  rw [← Primitive.finish_eq]
  rfl

theorem compute (p : Program) (ls r : Array Bits) (k n : Nat) (z : Bits) (o : Alu)
    (tail : List Step)
    (h : o.eval (r[k]?.getD 0) (r[k+1]?.getD 0) (r[k+2]?.getD 0) = some z) :
    execute p 512 (n+1) ⟨ls,r⟩ (.compute o k :: tail) =
      execute p 512 n ⟨ls,r.setIfInBounds k z⟩ tail := by
  conv => lhs; rw [execute,List.forIn_cons]; simp only [h]
  conv => rhs; rw [execute]
  rfl

theorem load (p : Program) (ls r : Array Bits) (k i n : Nat) (z : Bits) (tail : List Step)
    (h : ls[i]? = some z) :
    execute p 512 (n+1) ⟨ls,r⟩ (.read k i :: tail) =
      execute p 512 n ⟨ls,r.setIfInBounds k z⟩ tail := by
  conv => lhs; rw [execute,List.forIn_cons]; simp only [h]
  conv => rhs; rw [execute]
  rfl

theorem store (p : Program) (ls r : Array Bits) (i n : Nat) (z : Bits) (tail : List Step)
    (h : r[0]? = some z) :
    execute p 512 (n+1) ⟨ls,r⟩ (.write i 0 :: tail) =
      execute p 512 n ⟨ls.setIfInBounds i z,r⟩ tail := by
  conv => lhs; rw [execute,List.forIn_cons]; simp only [h]
  conv => rhs; rw [execute]
  rfl

theorem room {k : Nat} {ops : List Cmd} (h : fits k ops) : k ≤ 256 := by
  cases ops <;> simp [fits] at h <;> first | exact h | exact h.1

theorem program {s : Slots.State} {ops : List Cmd} {e : Expr} (p : Program) (fuel : Nat)
    (x y : Bits) (r : Array Bits) (size : r.size = 256) (stack : holds x y r s.stack)
    (space : fits s.stack.length ops) (ok : Slots.run ops s = some e) :
    (execute p 512 (fuel+7+ops.length) ⟨s.cells.map (Slots.raw x y),r⟩
      (emit s.stack.length ops)).bind (fun t => t.2.regs[0]?) = some (observe (value x y e)) := by
  induction ops generalizing s r with
  | nil =>
    rw [Slots.run] at ok
    split at ok
    · rename_i v last
      split at ok
      · rename_i free
        cases ok
        have slot := (Array.getElem?_eq_some_iff.mp free).choose
        rw [last,holds] at stack
        exact publish _ _ _ _ _ (by rw [Array.size_map]; omega) size stack.1
      contradiction
    contradiction
  | cons c ops ih =>
    rw [Slots.run] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨t,stepped,_,_,rest⟩ := ok
    obtain ⟨_,fit⟩ := Bool.and_eq_true_iff.mp space
    have next := room fit
    specialize ih (s := t)
    rw [List.length_cons,← Nat.add_assoc,emit]
    cases c with
    | load i =>
      rw [Slots.step] at stepped
      split at stepped
      · rename_i v found
        cases stepped
        rw [instr,load _ _ _ _ _ _ (value x y v) _ (by rw [Array.getElem?_map,found]; rfl)]
        exact ih _ (by simp [size]) (push stack v (by rw [height] at next; omega)) fit rest
      contradiction
    | store i =>
      rw [Slots.step] at stepped
      split at stepped
      · rename_i v last
        split at stepped
        · cases stepped
          rw [last,holds] at stack
          rw [last,instr,show [v].length-1 = 0 by rfl,store _ _ _ _ _ _ _ stack.1]
          rw [last] at fit
          have h := ih r size (by trivial) fit rest
          rw [Array.map_setIfInBounds] at h
          exact h
        contradiction
      contradiction
    | lit z =>
      cases stepped
      have h := ih _ (by simp [size])
        (push stack (.leaf (.literal z)) (by rw [height] at next; omega)) fit rest
      rw [execute] at h ⊢
      simp only [instr,List.forIn_cons]
      exact h
    | unary o =>
      rw [Slots.step] at stepped
      split at stepped
      · rename_i v es last
        cases stepped
        rw [last,holds] at stack
        rw [last,List.length_cons,height] at fit
        rw [last,instr,List.length_cons,Nat.add_sub_cancel]
        rw [compute _ _ _ _ _ (value x y (.unary o v)) _ _ (by rw [stack.1]; cases o <;> rfl)]
        exact ih _ (by simp [size]) (push stack.2 (.unary o v) (by have := room fit; omega)) fit rest
      contradiction
    | binary o =>
      rw [Slots.step] at stepped
      split at stepped
      · rename_i b a es last
        cases stepped
        rw [last,holds,holds,List.length_cons] at stack
        rw [last,List.length_cons,List.length_cons,height,Nat.add_sub_cancel] at fit
        rw [last,instr,List.length_cons,List.length_cons,show es.length+1+1-2 = es.length by omega]
        rw [compute _ _ _ _ _ (value x y (.binary o a b)) _ _
          (by rw [stack.2.1,stack.1]; cases o <;> rfl)]
        exact ih _ (by simp [size]) (push stack.2.2 (.binary o a b) (by have := room fit; omega)) fit rest
      contradiction

def method (n : Nat) (ops : List Cmd) : Method := ⟨[0x7c,0x7c],6+n,emit 0 ops⟩

def accepts (p : Program) (n : Nat) (ops : List Cmd) : Bool :=
  match p.methods[p.entry]? with
  | none => false
  | some f => f.args == (method n ops).args && f.locals == (method n ops).locals &&
      Primitive.sameSteps f.code (method n ops).code && fits 0 ops

theorem accepts_sound {p : Program} {n : Nat} {ops : List Cmd} (gate : accepts p n ops) :
    p.methods[p.entry]? = some (method n ops) ∧ fits 0 ops := by
  unfold accepts at gate
  split at gate
  · contradiction
  rename_i f h
  rcases f with ⟨args,locals,code⟩
  simp only [Bool.and_eq_true,beq_iff_eq] at gate
  obtain ⟨⟨⟨ha,hl⟩,hc⟩,fit⟩ := gate
  refine ⟨?_,fit⟩
  rw [h,ha,hl,Primitive.sameSteps_sound hc]

theorem initial (n : Nat) (ops : List Cmd) (x y : Bits) :
    frame (method n ops) [x,y] =
      ⟨(Slots.start n).cells.map (Slots.raw x y),Array.replicate 256 0⟩ := by
  simp only [frame,method,Slots.start,List.map_toArray,List.map_append,List.map_replicate,
    List.length_cons,List.length_nil,show 6+n-(0+1+1) = 4+n by omega, ← List.replicate_append_replicate,
    ← List.toArray_replicate,List.append_toArray]
  rfl

theorem run_ok {p : Program} {n : Nat} {ops : List Cmd} {e : Expr} (gate : accepts p n ops)
    (size : ops.length ≤ 512) (ran : Slots.run ops (Slots.start n) = some e) (x y : Bits) :
    run p [x.toNat,y.toNat] = some (observe (value x y e)) := by
  obtain ⟨entry,fit⟩ := accepts_sound gate
  have out := program (s := Slots.start n) p (1999993-ops.length) x y (Array.replicate 256 0)
    (by simp) (by trivial) fit ran
  rw [show 1999993-ops.length+7+ops.length = 2000000 by omega] at out
  have args : (method n ops).args = [0x7c,0x7c] := rfl
  simp [run,entry,args,guard,x.isLt,y.isLt,bits,initial]
  exact out

theorem lane {name : String} {web image : WasmBytes.Data} {p : Program} {n : Nat}
    {ops : List Cmd} {e : Expr} (plan : schedule name web = some p) (text : file name p = some image)
    (gate : accepts p n ops) (size : ops.length ≤ 512) (ran : Slots.run ops (Slots.start n) = some e)
    (count i : Nat) (data old : Nat → Bits) (active : i < count) :
    laneResult name web image count data old i =
      some (observe (value (data i) (data (count+i)) e)) := by
  have inputs : column data count i (method n ops).args.length =
      [(data i).toNat,(data (count+i)).toNat] := by
    change ([0,1] : List Nat).map (fun j => (data (count*j + i)).toNat) = _
    simp
  simp [laneResult,Nat.not_le.mpr active,plan,text,guard,(accepts_sound gate).1,
    inputs,run_ok gate size ran]

#print axioms lane
end Sator.FloatSource.Gpu.Local
