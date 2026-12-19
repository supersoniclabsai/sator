import FloatMachine

/-! Check the emitted numeric opcodes on arbitrary operands, independently
    of any concrete invocation. The arithmetic reference is Soft64. -/
namespace Sator.FloatSource.Machine
open Binary64 WasmBytes

def one (encoded : Option Data) (stack : Stack) : Option Stack := do
  let some (b::tail) := encoded | none
  let (.op code,[]) ← instruction b tail | none
  operate code stack

def opBytes (op : String) : Option Data :=
  (Web.opcode 64 op).map (fun b => [b])

private theorem asDouble (z : Bits) (s : Stack) :
    some (Value.double z :: s) = some (Value.double (bits z.toNat) :: s) := by
  simp [bits]

private theorem asFlag (b : Bool) (s : Stack) :
    some (flag b :: s) = some (Value.word (BitVec.ofNat 32 b.toNat) :: s) := by
  cases b <;> rfl

theorem arithmetic (x y : Bits) (s : Stack) (op : String)
    (valid : op ∈ ["+", "-", "*", "/"]) :
    one (opBytes op) (.double y :: .double x :: s) =
      (fop op x y).map (fun n => Value.double (bits n) :: s) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl
  · exact asDouble (Soft64.add x y) s
  · exact asDouble (Soft64.sub x y) s
  · exact asDouble (Soft64.mul x y) s
  · exact asDouble (Soft64.div x y) s

theorem comparisons (x y : Bits) (s : Stack) (op : String)
    (valid : op ∈ ["==", "!=", "<", ">", "<=", ">="]) :
    one (opBytes op) (.double y :: .double x :: s) =
      (fop op x y).map (fun n => Value.word (BitVec.ofNat 32 n) :: s) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl | rfl | rfl
  · exact asFlag (Soft64.equal x y) s
  · exact asFlag (!Soft64.equal x y) s
  · exact asFlag (Soft64.less x y) s
  · exact asFlag (Soft64.less y x) s
  · exact asFlag (Soft64.less x y || Soft64.equal x y) s
  · exact asFlag (Soft64.less y x || Soft64.equal x y) s

theorem builtins (x : Bits) (s : Stack) (base : Nat) (op : String)
    (valid : op ∈ ["sqrt", "abs"]) :
    one (Web.builtinCode base 64 64 op) (.double x :: s) =
      (builtin op 64 [x.toNat]).map (fun n => Value.double (bits n) :: s) := by
  have hx : bits x.toNat = x := by simp [bits]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl | rfl
  · change _ = some (.double (bits (Soft64.sqrt (bits x.toNat)).toNat) :: s)
    rw [hx]
    exact asDouble (Soft64.sqrt x) s
  · change _ = some (.double (bits (Soft64.abs (bits x.toNat)).toNat) :: s)
    rw [hx]
    exact asDouble (Soft64.abs x) s

theorem widen (x : Word) (s : Stack) (base : Nat) :
    one (Web.builtinCode base 32 64 "double") (.word x :: s) =
      (builtin "double" 32 [x.toNat]).map (fun n => Value.double (bits n) :: s) :=
  asDouble (Soft64.ofWord x.toNat) s

theorem saturate (x : Bits) (s : Stack) (base : Nat) :
    one (Web.builtinCode base 64 32 "word") (.double x :: s) =
      (builtin "word" 64 [x.toNat]).map (fun n => Value.word (BitVec.ofNat 32 n) :: s) := by
  change _ = some (.word (BitVec.ofNat 32 (Soft64.toWord (bits x.toNat))) :: s)
  have hx : bits x.toNat = x := by simp [bits]
  rw [hx]
  rfl

end Sator.FloatSource.Machine

#print axioms Sator.FloatSource.Machine.arithmetic
#print axioms Sator.FloatSource.Machine.comparisons
