import TensorEngine

/-! A fixed schedule has a clocked Boolean transition. A solver compares its
    two cut circuits with one common state bus and one common data bus. The
    extraction and solver decision are hypotheses of the trace theorem. -/
namespace Sator.TensorTransition
open TensorEngine

def registerBits (mask : Nat) : Nat :=
  let rowBits := ((List.range 5).map fun k => reg mask k * lanes k * width k).sum
  (1 + latency mask) + 10 + 64 + 10 * 64 + 10 * rowBits

theorem schedule_widths :
    registerBits 0 = 786 ∧ registerBits 5 = 1468 ∧ registerBits 15 = 1910 := by
  decide

abbrev Bus (n : Nat) := Fin n → Bool
abbrev Input := Bus (1 + 1 + 1 + 4 + 64)
abbrev Output := Bus (1 + 1 + 10 * 7)

-- Each register appears exactly once. Going from the named state bus to
-- physical Q locations and back also retains unreachable states.
structure Layout (n : Nat) where
  position : Fin n → Fin n
  label : Fin n → Fin n
  assigned : ∀ i, label (position i) = i
  covered : ∀ i, position (label i) = i

variable {n : Nat}

def Layout.read (a : Layout n) (q : Bus n) : Bus n := fun i => q (a.position i)
def Layout.drive (a : Layout n) (s : Bus n) : Bus n := fun i => s (a.label i)

theorem read_drive (a : Layout n) (s : Bus n) : a.read (a.drive s) = s := by
  funext i
  exact congrArg s (a.assigned i)

theorem drive_read (a : Layout n) (q : Bus n) : a.drive (a.read q) = q := by
  funext i
  exact congrArg q (a.covered i)

structure Circuit (n : Nat) where
  layout : Layout n
  next : Bus n → Input → Bus n
  observe : Bus n → Input → Output

variable (a b : Circuit n)

def Circuit.nextBus (c : Circuit n) (s : Bus n) (x : Input) : Bus n :=
  c.layout.read (c.next (c.layout.drive s) x)

def Circuit.outputBus (c : Circuit n) (s : Bus n) (x : Input) : Output :=
  c.observe (c.layout.drive s) x

-- A witness may be a D bit alone, even when every current output agrees.
def Mismatch : Prop :=
  ∃ (s : Bus n) (x : Input),
    (∃ i, a.nextBus s x i ≠ b.nextBus s x i) ∨
    (∃ i, a.outputBus s x i ≠ b.outputBus s x i)

def Agrees (q r : Bus n) : Prop := a.layout.read q = b.layout.read r

theorem one_step (ok : ¬ Mismatch a b) {q r : Bus n} (h : Agrees a b q r) (x : Input) :
    Agrees a b (a.next q x) (b.next r x) ∧ a.observe q x = b.observe r x := by
  let s := a.layout.read q
  have left : a.layout.drive s = q := drive_read _ _
  have right : b.layout.drive s = r := by
    change b.layout.drive (a.layout.read q) = r
    rw [show a.layout.read q = b.layout.read r from h, drive_read]
  have d : a.nextBus s x = b.nextBus s x := by
    funext i
    exact Classical.byContradiction fun bad => ok ⟨s, x, .inl ⟨i, bad⟩⟩
  have o : a.outputBus s x = b.outputBus s x := by
    funext i
    exact Classical.byContradiction fun bad => ok ⟨s, x, .inr ⟨i, bad⟩⟩
  simpa only [Agrees, Circuit.nextBus, Circuit.outputBus, left, right] using And.intro d o

def atEdge (c : Circuit n) (q : Bus n) (xs : Nat → Input) : Nat → Bus n
  | 0 => q
  | t + 1 => c.next (atEdge c q xs t) (xs t)

def Traces : Prop :=
  ∀ q r, Agrees a b q r → ∀ (xs : Nat → Input) (t : Nat),
    Agrees a b (atEdge a q xs t) (atEdge b r xs t) ∧
    a.observe (atEdge a q xs t) (xs t) = b.observe (atEdge b r xs t) (xs t)

theorem lockstep (ok : ¬ Mismatch a b) : Traces a b := by
  intro q r h xs t
  have states : Agrees a b (atEdge a q xs t) (atEdge b r xs t) := by
    induction t with
    | zero => exact h
    | succ t ih => exact (one_step a b ok ih (xs t)).1
  exact ⟨states, (one_step a b ok states (xs t)).2⟩

-- The converse uses the initial outputs and the state after a single edge.
-- Comparing only the outputs of a finite stream would not suffice.
theorem exact_check : ¬ Mismatch a b ↔ Traces a b := by
  refine ⟨lockstep a b, ?_⟩
  intro trace mismatch
  obtain ⟨s, x, bad⟩ := mismatch
  have initial : Agrees a b (a.layout.drive s) (b.layout.drive s) := by
    simp only [Agrees, read_drive]
  have run := trace _ _ initial (fun _ => x)
  rcases bad with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact hi (congrFun (show a.nextBus s x = b.nextBus s x from (run 1).1) i)
  · exact hi (congrFun (show a.outputBus s x = b.outputBus s x from (run 0).2) i)

#print axioms schedule_widths
#print axioms read_drive
#print axioms drive_read
#print axioms one_step
#print axioms lockstep
#print axioms exact_check

end Sator.TensorTransition
