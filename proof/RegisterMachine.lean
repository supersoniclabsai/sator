import RegisterBytes

/-! Execution of the decoded volatile-register subset. A cached pair records
    the two words last compared by CMP. Arithmetic discards that pair.
    MOV, SETcc, MOVZX and CMOVcc all preserve the comparison flags.
    Reordering hints only change the normal form used during proof checking. -/
namespace Sator.RegisterBytes
open Core

structure Initial where
  regs : Env
  compared : Option (W × W)

structure State extends Initial where
  frame : Nat → Option W

def start (arity : Nat) (args : Env) (s : Initial) : State :=
  ⟨s,fun i => if i < arity then some (args i) else none⟩

def Arg.read (s : State) : Arg → W
  | .imm x => x
  | .reg r => s.regs r

def State.write (s : State) (r : Nat) (x : W) : State := { s with regs := put s.regs r x }

structure Hint where
  flip : Bool
  raw : Bool

/-- Keep the operator symbols abstract during per-method kernel reduction.
    This avoids expanding arithmetic on arbitrary words with large literals. -/
structure Operations where
  binary : Op → W → W → W
  select : W → W → W → W

def standard : Operations := ⟨Op.eval, fun c a b => if c = 1 then a else b⟩

def ordered (ops : Operations) (flip : Bool) (op : Op) (x y : W) : W :=
  if flip && Register.commutative op then ops.binary op y x else ops.binary op x y

theorem ordered_ok (flip : Bool) (op : Op) (x y : W) :
    ordered standard flip op x y = op.eval x y := by
  unfold ordered
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact (Register.swap op x y h.2).symm
  · rfl

def inverse : Op → Op
  | .eq => .ne | .ne => .eq | .lt => .ge | .ge => .lt
  | .le => .gt | .gt => .le
  | o => o

theorem inverse_ok (o : Op) (f : Register.Flags) (h : Register.isCmp o) :
    Register.isCmp (inverse o) ∧ Register.cond f (inverse o) = !Register.cond f o := by
  cases o <;> simp_all [Register.isCmp, inverse, Register.cond]

def tested (ops : Operations) (raw : Bool) (op : Op) (x y : W) : W :=
  if raw && op == .eq && y == 1 then x else ops.binary op x y

theorem tested_ok (raw : Bool) (op : Op) (x y a b : W) :
    standard.select (tested standard raw op x y) a b = (if op.eval x y = 1 then a else b) := by
  change (if tested standard raw op x y = 1 then a else b) = _
  unfold tested
  split
  · rename_i h
    simp at h
    rcases h with ⟨⟨_,rfl⟩,rfl⟩
    by_cases e : x = 1 <;> simp [Op.eval, bit, e]
  · rfl

def choice (ops : Operations) (h : Hint) (op : Op) (x y src dst : W) : W :=
  if h.flip then
    ops.select (tested ops h.raw (inverse op) x y) dst src
  else
    ops.select (tested ops h.raw op x y) src dst

theorem choice_ok (h : Hint) (op : Op) (x y src dst : W) (ok : Register.isCmp op) :
    choice standard h op x y src dst =
    (if Register.cond (Register.cmp x y) op then src else dst) := by
  unfold choice
  split
  · have inv := inverse_ok op (Register.cmp x y) ok
    rw [tested_ok, ← Register.fuse_select _ _ _ _ _ inv.1, inv.2, Register.invert]
  · rw [tested_ok, ← Register.fuse_select _ _ _ _ _ ok]

/-- With normalize=none, execute using the physical register order and
    x86 carry and zero flags. Neither path can read a stale comparison. -/
def step (normalize : Option Operations) (hint : Hint) (s : State) : Ins → Option State
  | .load d i => (s.frame i).map (s.write d)
  | .store r i => some { s with frame := put s.frame i (some (s.regs r)) }
  | .mov d a => some (s.write d (a.read s))
  | .alu op d r a =>
    let x := s.regs r
    let y := a.read s
    let v := match normalize with
      | some ops => ordered ops hint.flip op x y
      | none => op.eval x y
    some ⟨⟨put s.regs d v, none⟩, s.frame⟩
  | .cmp r a => some { s with compared := some (s.regs r, a.read s) }
  | .setcc op d => do
    if !Register.isCmp op then return ← none
    let (x,y) ← s.compared
    let v := match normalize with
      | some ops => ordered ops hint.flip op x y
      | none => bit (Register.cond (Register.cmp x y) op)
    return s.write d v
  | .cmov op d r => do
    if !Register.isCmp op then return ← none
    let (x,y) ← s.compared
    let v := match normalize with
      | some ops => choice ops hint op x y (s.regs r) (s.regs d)
      | none => if Register.cond (Register.cmp x y) op then s.regs r else s.regs d
    return s.write d v

theorem step_ok (h h' : Hint) (s : State) (i : Ins) :
    step (some standard) h s i = step none h' s i := by
  cases i with
  | alu => simp [step, ordered_ok]
  | setcc op d =>
    by_cases ok : Register.isCmp op = true
    · simp [step, ok, ordered_ok, Register.flags_ok op _ _ ok]
    · simp [step, ok]
  | cmov op d r =>
    by_cases ok : Register.isCmp op = true
    · simp [step, ok, choice_ok _ op _ _ _ _ ok]
    · simp [step, ok]
  | _ => rfl

def advance (hints : List Hint) : Ins → List Hint
  | .alu .. | .setcc .. | .cmov .. => hints.tail
  | _ => hints

def run (normalize : Option Operations) : List Hint → State → List Ins → Option State
  | _, s, [] => some s
  | hs, s, i::is => do
    let next ← step normalize (hs.headD ⟨false,false⟩) s i
    run normalize (advance hs i) next is

theorem run_ok (hs : List Hint) (s : State) (xs : List Ins) :
    run (some standard) hs s xs = run none [] s xs := by
  induction xs generalizing hs s with
  | nil => rfl
  | cons i is ih =>
    have emp : advance [] i = [] := by cases i <;> rfl
    simp only [run, step_ok _ (List.headD [] ⟨false,false⟩), emp, ih]

def eval (normalize : Option Operations) (hs : List Hint) (arity slots : Nat) (bs : Code)
    (args : Env) (s : Initial) : Option W := do
  let program ← decode arity slots bs
  let last ← run normalize hs (start arity args s) program
  return last.regs 0

theorem no_trusted_hints (hs : List Hint) (arity slots : Nat) (bs : Code) (args : Env) (s : Initial) :
    eval (some standard) hs arity slots bs args s = eval none [] arity slots bs args s := by
  simp only [eval, run_ok]

theorem uninitialized {i d : Nat} {s : State} (h : s.frame i = none) (hint : Hint) :
    step none hint s (.load d i) = none := by simp [step,h]

theorem read_after_spill (s : State) (r d i : Nat) (h k : Hint) :
    ((step none h s (.store r i)).bind fun t => step none k t (.load d i)).map
      (fun g => g.regs d) = some (s.regs r) := by
  simp [step,put,State.write]

theorem other_slot (s : State) (r i j : Nat) (ne : j ≠ i) (h : Hint) :
    (step none h s (.store r i)).bind (fun t => t.frame j) = s.frame j := by
  simp [step,put,ne]

#print axioms step_ok
#print axioms no_trusted_hints
#print axioms uninitialized
#print axioms read_after_spill
#print axioms other_slot
end Sator.RegisterBytes
