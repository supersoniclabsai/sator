import Std

/-! Raw register transport and the observable bits of a kernel F64 result.
    Floating point arithmetic is outside this model. -/
namespace Sator.Binary64

abbrev Word := BitVec 32
abbrev Bits := BitVec 64

def hostJoin (lo hi : Word) : Bits :=
  lo.setWidth 64 ||| (hi.setWidth 64 <<< 32)

def hostPair (x : Bits) : Word × Word :=
  (x.setWidth 32, (x >>> 32).setWidth 32)

def deviceJoin (lo hi : Word) : Bits := hi ++ lo

def devicePair (x : Bits) : Word × Word :=
  (x.extractLsb' 0 32, x.extractLsb' 32 32)

theorem host_join (lo hi : Word) : hostJoin lo hi = deviceJoin lo hi := by
  unfold hostJoin deviceJoin
  rw [BitVec.or_comm, ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  exact BitVec.setWidth_eq _

theorem host_pair (x : Bits) : hostPair x = devicePair x := by
  unfold hostPair devicePair
  rw [BitVec.setWidth_eq_extractLsb' (by decide), BitVec.setWidth_ushiftRight_eq_extractLsb]

theorem words (lo hi : Word) : devicePair (deviceJoin lo hi) = (lo, hi) := by
  unfold devicePair deviceJoin
  rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]

theorem register (x : Bits) :
    deviceJoin (devicePair x).1 (devicePair x).2 = x := by
  exact BitVec.extractLsb'_append_extractLsb' (w := 32) (len := 32) (x := x)

def isNaN (x : Bits) : Bool :=
  (x.extractLsb' 52 11 == 2047) && (x.extractLsb' 0 52 != 0)

def canonical : Bits := 0x7ff8000000000000

def observe (x : Bits) : Bits := if isNaN x then canonical else x

theorem idempotent (x : Bits) : observe (observe x) = observe x := by
  by_cases h : isNaN x = true
  · rw [show observe x = canonical from ite_eq_left h]
    decide
  · rw [show observe x = x from ite_eq_right h]
    exact ite_eq_right h

theorem same_result (x : Bits) :
    let p := devicePair (observe x)
    hostJoin p.1 p.2 = observe x ∧ p = hostPair (observe x) := by
  dsimp only
  rw [host_join, register, host_pair]
  exact ⟨rfl, rfl⟩

theorem capture (lo hi : Word) :
    hostPair (observe (hostJoin lo hi)) =
      if isNaN (deviceJoin lo hi) then (0, 0x7ff80000) else (lo, hi) := by
  rw [host_join, host_pair]
  unfold observe
  split
  · decide
  · exact words lo hi

def plane (n p i : Nat) := p * n + i

theorem within {n p i width : Nat} (lane : i < n) (room : p+2 ≤ width) :
    plane n p i < plane n (p+1) i ∧ plane n (p+1) i < width*n := by
  have limit := Nat.mul_le_mul_right n room
  unfold plane
  rw [Nat.add_mul, Nat.one_mul]
  rw [Nat.add_mul, Nat.two_mul] at limit
  omega

theorem recover {n i : Nat} (lane : i < n) (p : Nat) :
    plane n p i / n = p ∧ plane n p i % n = i := by
  unfold plane
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : n > 0), Nat.div_eq_of_lt lane,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lane, Nat.zero_add]
  exact ⟨rfl, rfl⟩

end Sator.Binary64
