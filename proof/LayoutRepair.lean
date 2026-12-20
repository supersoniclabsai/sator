import Std

namespace Sator.LayoutRepair

variable {B : Type} [DecidableEq B]

-- 'accepted' includes DRC, LVS, the delay limit and exact replay.
-- 'parses' is independent of the rule checks so faults can be recovered.
def restore (parses accepted : B → Bool) (goal input : B) : Option B :=
  if parses input then
    let candidate := if input = goal ∧ accepted input then input else goal
    if parses candidate && accepted candidate then some candidate else none
  else none

theorem result (p a : B → Bool) (g x : B) :
    restore p a g x = if p x && p g && a g then some g else none := by
  by_cases h : x = g
  · subst x
    cases hp : p g <;> cases ha : a g <;> simp [restore, hp, ha]
  · cases hx : p x <;> simp [restore, hx, h]

theorem recheck {p a : B → Bool} {g x y : B} (ok : restore p a g x = some y) :
    p x ∧ p y ∧ a y ∧ y = g := by
  rw [result] at ok
  split at ok
  · rename_i h
    have same : g = y := Option.some.inj ok
    subst y
    simpa [and_assoc] using h
  · contradiction

theorem idempotent {p a : B → Bool} {g x y : B} (ok : restore p a g x = some y) :
    restore p a g y = some y := by
  obtain ⟨_, py, ay, rfl⟩ := recheck ok
  simp [result, py, ay]

theorem no_late_result (p a : B → Bool) (g x : B) (late : a g = false) :
    restore p a g x = none := by simp [result, late]

theorem corrupt_input (p a : B → Bool) (g x : B) (bad : p x = false) :
    restore p a g x = none := by simp [result, bad]

variable {Pin Net Track : Type}
def Agreement (logical : Pin → Net) (physical : Pin → Track) :=
  ∀ u v, logical u = logical v ↔ physical u = physical v

theorem split_net {l : Pin → Net} {r : Pin → Track} {u v : Pin}
    (intact : l u = l v) (cut : r u ≠ r v) : ¬Agreement l r :=
  fun ok => cut ((ok u v).mp intact)

theorem bridge {l : Pin → Net} {r : Pin → Track} {u v : Pin}
    (independent : l u ≠ l v) (connected : r u = r v) : ¬Agreement l r :=
  fun ok => independent ((ok u v).mpr connected)

theorem split_clearance {x y : Nat} (h : x < y) :
    400 * (x+1) + 60 + 100 ≤ 400 * (y+1) - 60 := by omega

end Sator.LayoutRepair
