import Core

/-! Local refinement obligations for the scalar register allocator.
Locations separate parameters, scratch registers and constants.
The allocation theorem allows reuse *only* after the last read.
-/
namespace Sator.Register
open Core

inductive Loc where
  | reg (r : Nat)
  | param (i : Nat)
  | literal (x : W)
  deriving DecidableEq

structure CPU where
  regs : Env
  args : Env

def read (s : CPU) : Loc → W
  | .reg r => s.regs r
  | .param i => s.args i
  | .literal x => x

def write (s : CPU) (r : Nat) (v : W) : CPU := { s with regs := put s.regs r v }

theorem write_frame (s : CPU) (r : Nat) (v : W) (l : Loc) (h : l ≠ .reg r) :
    read (write s r v) l = read s l := by
  cases l <;> simp_all [write,read,put]

abbrev Layout := Nat → Loc
def Agree (live : Nat → Prop) (loc : Layout) (s : CPU) (ρ : Env) :=
  ∀ i, live i → read s (loc i) = ρ i

theorem allocate {live next : Nat → Prop} {loc : Layout} {s : CPU} {ρ : Env}
    (a : Agree live loc s ρ) (dst r : Nat) (v : W)
    (free : ∀ i, next i → i ≠ dst → live i ∧ loc i ≠ .reg r) :
    Agree next (put loc dst (.reg r)) (write s r v) (put ρ dst v) := by
  intro i hi
  by_cases e : i = dst
  · simp [e, read, write, put]
  · have h := free i hi e
    simp [put, e, write_frame s r v _ h.2, a i h.1]

theorem constant {live next : Nat → Prop} {loc : Layout} {s : CPU} {ρ : Env}
    (a : Agree live loc s ρ) (dst : Nat) (v : W)
    (keep : ∀ i, next i → i ≠ dst → live i) :
    Agree next (put loc dst (.literal v)) s (put ρ dst v) := by
  intro i hi
  by_cases e : i = dst
  · simp [put, e, read]
  · simpa [put,e] using a i (keep i hi e)

theorem destructive {live : Nat → Prop} {loc : Layout} {s : CPU} {ρ : Env}
    (a : Agree live loc s ρ) (i j r : Nat) (op : Op) (hi : live i) (hj : live j)
    (left : loc i = .reg r) :
    op.eval (s.regs r) (read s (loc j)) = op.eval (ρ i) (ρ j) := by
  have h := a i hi
  rw [left,read] at h
  rw [h, a j hj]

def commutative : Op → Bool
  | .add | .mul | .band | .bor | .bxor | .eq | .ne => true
  | _ => false

theorem swap (op : Op) (x y : W) (ok : commutative op) :
    op.eval x y = op.eval y x := by
  cases op <;> simp_all [commutative, Op.eval, BitVec.add_comm, BitVec.mul_comm,
    BitVec.and_comm, BitVec.or_comm, BitVec.xor_comm, BEq.comm, bne_comm]

structure Flags where
  zero : Bool
  carry : Bool

def cmp (x y : W) : Flags := ⟨x == y, decide (x < y)⟩
def cond (f : Flags) : Op → Bool
  | .eq => f.zero | .ne => !f.zero | .lt => f.carry | .ge => !f.carry
  | .le => f.carry || f.zero | .gt => !(f.carry || f.zero)
  | _ => false

def isCmp : Op → Bool
  | .lt | .le | .gt | .ge | .eq | .ne => true
  | _ => false

theorem flags_ok (o : Op) (x y : W) (h : isCmp o) :
    bit (cond (cmp x y) o) = o.eval x y := by
  cases o <;> simp_all [isCmp, Op.eval, cond, cmp, bit] <;> grind

theorem fuse_select (o : Op) (x y yes no : W) (h : isCmp o) :
    (if cond (cmp x y) o then yes else no) =
    (if o.eval x y = 1 then yes else no) := by
  rw [← flags_ok o x y h]
  cases cond (cmp x y) o <;> simp [bit]

theorem invert (c : Bool) (yes no : W) :
    (if !c then no else yes) = (if c then yes else no) := by cases c <;> rfl

theorem mul_low (x y : W) : x * y = BitVec.ofNat 32 (x.toNat*y.toNat) := rfl

#print axioms allocate
#print axioms constant
#print axioms destructive
#print axioms swap
#print axioms fuse_select
#print axioms invert
end Sator.Register
