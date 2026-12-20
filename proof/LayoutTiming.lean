import Std

/-! Channel assignment, path witnesses and bounded search. Gates and delays
    are properties of a fixed graph. The hardware delay law is an input. -/
namespace Sator.LayoutTiming

def pin (slot index : Nat) := 400 * (3 * slot + index + 1)
def track (row : Nat) := 1000 + 260 * row
def length (x y row : Nat) := max x y - min x y + 2 * (track row - 500)
def wire (d loads : Nat) := 6 + (d + 499) / 500 + 2 * loads

theorem one_slot (position : Nat → Nat) (unique : Function.Injective position)
    {a b j k : Nat} (hj : j < 3) (hk : k < 3) :
    pin (position a) j = pin (position b) k ↔ a = b ∧ j = k := by
  unfold pin
  constructor
  · intro h
    exact ⟨unique (by omega), by omega⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def middle (a b : Nat) := a + b

theorem span_join {a b c d p : Nat} (old : (a ≤ p ∧ p ≤ b) ∨ (c ≤ p ∧ p ≤ d)) :
    min a c ≤ p ∧ p ≤ max b d := by omega

theorem centers_ordered {a b c d : Nat} (left : a ≤ b) (right : c ≤ d) (gap : b < c) :
    middle a b < middle c d := by unfold middle; omega

theorem centered {a b : Nat} (h : a ≤ b) :
    2 * a ≤ middle a b ∧ middle a b ≤ 2 * b := by unfold middle; omega

theorem horizontal_reuse {last x : Nat} (ok : last + 220 ≤ x) :
    last + 60 + 100 ≤ x - 60 := by omega

theorem vertical_reuse {r s : Nat} (lt : r < s) :
    track r + 60 + 100 ≤ track s - 60 := by
  unfold track
  omega

-- Track allocation reserves the rightmost contact on each open track.
-- A new left end is no earlier than any previously assigned left end.
theorem allocation_conflict {left right previous last : Nat}
    (start : previous ≤ left) (span : left ≤ right) (occupied : left < last + 220) :
    ¬(last + 220 ≤ left ∨ right + 220 ≤ previous) := by omega

theorem drop_length (x y r : Nat) (ordered : x ≤ y) :
    length x y r = track r - 500 + (y - x) + (track r - 500) := by
  unfold length track
  omega

theorem rounded (n : Nat) :
    n ≤ 500 * ((n + 499) / 500) ∧ 500 * ((n + 499) / 500) < n + 500 := by omega

theorem arc_bound {a b i j r f : Nat} (ha : a < 4096) (hb : b < 4096)
    (hi : i < 3) (hj : j < 3) (hr : r < 4096) (hf : f ≤ 8192) :
    length (pin a i) (pin b j) r < 7100000 ∧
    wire (length (pin a i) (pin b j) r) f + 31 ≤ 31000 := by
  unfold wire length pin track
  omega

-- Sum trunk and stem length in 20 nm ticks, without narrowing a fit.
theorem conductor_fits {trunks stems total : Nat} (h : trunks ≤ 4096)
    (s : stems ≤ 12288) (bound : total ≤ trunks * 245760 + stems * 53260) :
    total < 2^32 := by omega

theorem tick_length {a b i j r : Nat} :
    (max (pin a i) (pin b j) - min (pin a i) (pin b j)) % 20 = 0 ∧
      (track r - 500) % 20 = 0 := by
  unfold pin track
  omega

theorem step {a b u v gate : Nat} :
    let t := max (a + u) (b + v) + gate
    a + u + gate ≤ t ∧ b + v + gate ≤ t ∧
    (t = a + u + gate ∨ t = b + v + gate) := by omega

-- An edge carries the route delay plus the destination's cell delay.
structure Timing where
  start : Nat → Prop
  edge : Nat → Nat → Nat → Prop
  earlier : ∀ i j d, edge i j d → i < j
  driven : ∀ i j d, edge i j d → ¬start j
  bounded : ∀ i j d, edge i j d → d ≤ 31000

inductive Path (g : Timing) : Nat → Nat → Prop where
  | launch (i : Nat) (h : g.start i) : Path g i 0
  | advance {i j d t : Nat} (p : Path g i t) (h : g.edge i j d) : Path g j (t+d)

structure Checked (g : Timing) (time : Nat → Nat) : Prop where
  origin : ∀ i, g.start i → time i = 0
  upper : ∀ i j d, g.edge i j d → time i + d ≤ time j
  critical : ∀ j, ¬g.start j → ∃ i d, g.edge i j d ∧ time j = time i + d

variable {g : Timing} {time : Nat → Nat}

theorem upper (ok : Checked g time) {i n : Nat} (p : Path g i n) : n ≤ time i := by
  induction p with
  | launch => omega
  | @advance a b d t _ arc ih =>
    exact Nat.le_trans (Nat.add_le_add_right ih d) (ok.upper a b d arc)

theorem attained (ok : Checked g time) (j : Nat) : Path g j (time j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases s : g.start j
    · rw [ok.origin _ s]
      exact .launch j s
    obtain ⟨i,d,a,t⟩ := ok.critical j s
    rw [t]
    exact .advance (ih i (g.earlier i j d a)) a

theorem word_fits {i n : Nat} (small : i < 4096) (p : Path g i n) :
    n ≤ 31000 * i ∧ n < 2^32 := by
  induction p with
  | launch => omega
  | @advance a b d t _ arc ih =>
    have lt := g.earlier a b d arc
    have per := g.bounded a b d arc
    have prior := ih (by omega)
    omega

theorem slack (ok : Checked g time) (i budget : Nat) :
    time i ≤ budget ↔ ∀ t, Path g i t → t ≤ budget :=
  ⟨fun goal _ p => Nat.le_trans (upper ok p) goal, fun h => h _ (attained ok i)⟩

structure Metric where
  delay : Nat
  conductor : Nat
  tracks : Nat

def before (a b : Metric) : Prop :=
  a.delay < b.delay ∨ (a.delay = b.delay ∧
    (a.conductor < b.conductor ∨ (a.conductor = b.conductor ∧ a.tracks ≤ b.tracks)))

instance (a b : Metric) : Decidable (before a b) := by unfold before; infer_instance

theorem trans (a b c : Metric) (ab : before a b) (bc : before b c) : before a c := by
  unfold before at *
  omega

def better (a b : Metric) := if before a b then a else b

theorem local_choice (a b : Metric) : before (better a b) a ∧ before (better a b) b := by
  unfold better
  split <;> unfold before at * <;> constructor <;> omega

theorem search (base : Metric) (xs : List Metric) :
    let best := xs.foldl better base
    best ∈ base :: xs ∧ ∀ x ∈ base :: xs, before best x := by
  induction xs generalizing base with
  | nil => simp [before]
  | cons x xs ih =>
    dsimp
    obtain ⟨mem, dominates⟩ := ih (better base x)
    obtain ⟨a,b⟩ := local_choice base x
    have h := dominates _ List.mem_cons_self
    constructor
    · rcases List.mem_cons.mp mem with eq | rest
      · rw [eq]
        unfold better
        split <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rest)
    · intro y member
      rcases List.mem_cons.mp member with rfl | other
      · exact trans _ _ _ h a
      rcases List.mem_cons.mp other with rfl | rest
      · exact trans _ _ _ h b
      · exact dominates _ (List.mem_cons_of_mem _ rest)

-- A repaired stream is released only after recovering its shapes and
-- comparing the extracted partition against the requested graph again.
def publish (readback rules equal within : Bool) := readback && rules && equal && within

theorem release {a b c d : Bool} :
    publish a b c d = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true := by
  simp [publish, and_assoc]

end Sator.LayoutTiming
