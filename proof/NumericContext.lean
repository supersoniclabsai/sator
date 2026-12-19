import Std
import SignedWords

namespace Sator.NumericContext

inductive Outcome (α : Type) where
  | next
  | returned (x : α)
  deriving DecidableEq

def expression (terminal : Bool) (x : α) : Outcome α :=
  if terminal then .returned x else .next

def follow (action rest : Outcome α) : Outcome α :=
  match action with
  | .next => rest
  | .returned x => .returned x

theorem continuation (outer last : Bool) (x : α) (rest : Outcome α) :
    follow (expression (outer && last) x) rest =
      if outer ∧ last then .returned x else rest := by
  cases outer <;> cases last <;> rfl

theorem branch (guard : Bool) (yes no : α) (rest : Outcome α) :
    follow (if guard then expression false yes else expression false no) rest = rest := by
  cases guard <;> rfl

theorem nested_tail (path : List Bool) (x : α) (rest : Outcome α) :
    follow (expression (path.all id) x) rest =
      if ∀ b ∈ path, b = true then .returned x else rest := by
  simp [expression, List.all_eq_true]
  split <;> rfl

-- Binding powers of the classic arithmetic and bit operators are shifted
-- by two slots above the additional short-circuit levels.
def level (p : Nat) : Nat := if p < 5 then p + 2 else p + 3

theorem precedence (p q : Nat) : level p < level q ↔ p < q := by
  unfold level
  split <;> split <;> omega

inductive Width where
  | small
  | wide
  deriving DecidableEq

def pick (context : Option Width) (fallback : Width) : Width := context.getD fallback

theorem independent_distance (expected a b : Width) :
    pick (some expected) a = pick (some expected) b := rfl

theorem shift_32 (x : BitVec 32) (distance : Nat) :
    (x.sshiftRight ((distance % 2^32) % 32)).toInt = x.toInt >>> (distance % 32) := by
  rw [(SignedWords.low_count distance).1, SignedWords.arithmetic_shift]

theorem shift_64 (x : BitVec 64) (distance : Nat) :
    (x.sshiftRight ((distance % 2^32) % 64)).toInt = x.toInt >>> (distance % 64) := by
  rw [(SignedWords.low_count distance).2, SignedWords.arithmetic_shift]

theorem negative_extent (x : Int) (h : x < 0) :
    ¬ ∃ n, SignedWords.asNat x = some n := by
  rw [(SignedWords.negative x).mpr h]
  simp

theorem selection (P : α → Prop) (x y : α) (hp : P x) (hq : P y) (b : Bool) :
    P (if b then x else y) := by
  cases b
  · exact hq
  · exact hp

end Sator.NumericContext
