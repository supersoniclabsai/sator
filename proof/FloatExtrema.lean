import FloatMachine
import FloatSelect

/-! Execute the comparison, selection and NaN normalization emitted for
    binary64 min/max. Ties retain the first operand, including its zero sign. -/
namespace Sator.FloatSource.Machine.Extrema
open Binary64 Soft64

def takeY (small : Bool) (x y : Bits) : Bool :=
  let le := if small then less x y || equal x y else less y x || equal x y
  (((if le then 1 else 0 : BitVec 32) ||| (if !equal y y then 1 else 0 : BitVec 32)) == 0)

def selectCode (small : Bool) : List Ins :=
  [.read 0,.read 1,.write 3,.write 2,.read 2,.read 3,.read 2,.read 3,
   .op (if small then 0x65 else 0x66),.read 3,.read 3,.op 0x62,.op 0x72,.op 0x1b]

def publish : List Ins :=
  [.write 2,.read 2,.literal (.double canonical),.read 2,.read 2,.op 0x61,.op 0x1b]

def slots : List Value := [.double 0,.double 0,.word 0,.word 0]

def selectValue (small : Bool) (x y : Bits) : Value :=
  if takeY small x y then .double y else .double x

set_option maxHeartbeats 900000 in
theorem step (fs : Array Func) (small : Bool) (x y : Bits) :
    execute fs 512 2000000 (Value.double x :: Value.double y :: slots).toArray (selectCode small ++ publish) =
    execute fs 512 1999987 #[.double x,.double y,.double x,.double y,.word 0,.word 0]
      (.literal (selectValue small x y) :: publish) := by
  cases small <;> rfl

def pick (small : Bool) (x y : Bits) := if takeY small x y then y else x

theorem value_eq (small : Bool) (x y : Bits) :
    selectValue small x y = .double (pick small x y) := by
  unfold selectValue pick
  split <;> rfl

theorem observed (small : Bool) (x y : Bits) :
    observe (pick small x y) = observe (if small then minimum x y else maximum x y) := by
  have reflexive : equal y y = !isNaN y := by simp [equal]
  cases hx : isNaN x <;> cases hy : isNaN y
  · have xy := Web.ordered x y hx hy
    have yx : (less y x || equal x y) = !less x y := by
      have swap : (x == y) = (y == x) := by
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq,beq_iff_eq]
        exact ⟨fun h => h.symm,fun h => h.symm⟩
      have eq : equal x y = equal y x := by
        unfold equal
        rw [swap,Bool.or_comm (isNaN x) (isNaN y),Bool.and_comm (zero x) (zero y)]
      rw [eq]
      exact Web.ordered y x hy hx
    cases small
    · cases h : less x y <;> simp [pick,takeY,reflexive,yx,hy,maximum,hx,h]
    · cases h : less y x <;> simp [pick,takeY,reflexive,xy,hy,minimum,hx,h]
  all_goals cases small <;> simp [pick,takeY,hy,hx,minimum,maximum,less,equal,observe]

theorem publish_ok (fs : Array Func) (x y z : Bits) :
    (execute fs 512 1999987 #[.double x,.double y,.double x,.double y,.word 0,.word 0]
      (.literal (.double z) :: publish)).map (fun p => p.2.2) = some [.double (observe z)] := by
  let v : Value := if ((if equal z z then 1 else 0 : BitVec 32) == 0) then .double canonical else .double z
  refine Eq.trans (b := some [v]) (by rfl) ?_
  cases h : isNaN z <;> simp [v,equal,observe,h]

theorem run (fs : Array Func) (small : Bool) (x y : Bits) :
    (execute fs 512 2000000 (Value.double x :: Value.double y :: slots).toArray
      (selectCode small ++ publish)).map (fun p => p.2.2) =
      some [.double (observe (if small then minimum x y else maximum x y))] := by
  rw [step,value_eq,publish_ok,observed]

#print axioms run
end Sator.FloatSource.Machine.Extrema
