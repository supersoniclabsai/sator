import Std

/-! An abstract cell row with one vertical stem and one via per routed
    terminal. The extraction pass must validate this topology from the
    actual geometry before applying the component theorem. -/
namespace Sator.LayoutGeometry

def center (site : Nat) := 400 * (site + 1)

theorem pin_address (slot pin : Nat) :
    center (3 * slot + pin) = 200 + 1200 * slot + (200 + 400 * pin) := by
  unfold center
  omega

theorem pin_unique {s t i j : Nat} (hi : i < 3) (hj : j < 3) :
    center (3 * s + i) = center (3 * t + j) ↔ s = t ∧ i = j := by
  unfold center
  omega

theorem site_clearance {a b : Nat} (h : a < b) :
    center a + 60 + 100 ≤ center b - 60 ∧ center a + 30 + 100 ≤ center b - 30 := by
  unfold center
  omega

theorem track_clearance {y z : Nat} (h : y ≤ z) (lo : 1000 ≤ y) :
    y + 60 + 100 ≤ z - 60 ↔ y + 220 ≤ z := by omega

def Encloses (low high c : Nat) : Prop := low + 20 ≤ c - 30 ∧ c + 30 + 20 ≤ high

theorem via_enclosure {left right site y : Nat}
    (xl : left ≤ site) (xr : site ≤ right) (trunk : 1000 ≤ y) :
    Encloses (center left - 60) (center right + 60) (center site) ∧
    Encloses (y - 60) (y + 60) y ∧
    Encloses (center site - 60) (center site + 60) (center site) ∧
    Encloses 440 (y + 60) y := by
  unfold Encloses center
  omega

-- During extraction a trunk claims a site only at its via height.
theorem unique_track {x y a b c d u v : Nat}
    (contains : a ≤ x ∧ x ≤ b ∧ c ≤ x ∧ x ≤ d)
    (spaced : b < c ∨ d < a ∨ u + 220 ≤ v ∨ v + 220 ≤ u)
    (first : y = u) : y ≠ v := by omega

variable {P T N : Type}

inductive Part (P T : Type)
  | pin (p : P)
  | stem (p : P)
  | via (p : P)
  | trunk (t : T)

-- P indexes participating physical sites. join is determined by the
-- three metal and via layers, without access to any intended net labels.
variable (join : P → T)

def component : Part P T → T
  | .pin p | .stem p | .via p => join p
  | .trunk t => t

inductive Path : Part P T → Part P T → Prop
  | refl (a) : Path a a
  | touch (p) : Path (.pin p) (.stem p)
  | lower (p) : Path (.stem p) (.via p)
  | upper (p) : Path (.via p) (.trunk (join p))
  | reverse {a b} : Path a b → Path b a
  | trans {a b c} : Path a b → Path b c → Path a c

theorem path_component {a b : Part P T} (h : Path join a b) :
    component join a = component join b := by
  induction h with
  | refl | touch | lower | upper => rfl
  | reverse _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

theorem to_trunk (a : Part P T) : Path join a (.trunk (component join a)) := by
  cases a with
  | pin p => exact .trans (.touch p) (.trans (.lower p) (.upper p))
  | stem p => exact .trans (.lower p) (.upper p)
  | via p => exact .upper p
  | trunk t => exact .refl _

theorem extraction (a b : Part P T) :
    Path join a b ↔ component join a = component join b := by
  refine ⟨path_component join, fun same => ?_⟩
  have first := to_trunk join a
  rw [same] at first
  exact .trans first (.reverse (to_trunk join b))

variable (net : P → N) (forward : N → Option T) (backward : T → Option N)

theorem no_open (registered : ∀ p, forward (net p) = some (join p)) {p q : P}
    (h : net p = net q) : Path join (.pin p) (.pin q) := by
  apply (extraction join _ _).mpr
  change join p = join q
  exact Option.some.inj (by rw [← registered, ← registered, h])

theorem no_short (registered : ∀ p, backward (join p) = some (net p)) {p q : P}
    (h : Path join (.pin p) (.pin q)) : net p = net q := by
  have same : join p = join q := path_component join h
  exact Option.some.inj (by rw [← registered, ← registered, same])

theorem lvs (allNets : ∀ p, forward (net p) = some (join p))
    (allTracks : ∀ p, backward (join p) = some (net p)) (p q : P) :
    Path join (.pin p) (.pin q) ↔ net p = net q :=
  ⟨no_short join net backward allTracks, no_open join net forward allNets⟩

-- The reader accepts the single canonical rectangle encoding. Numeric
-- fields are decoded first and all other bytes must match the record.
structure Rectangle where
  layer : Nat
  datatype : Nat
  left : Nat
  bottom : Nat
  right : Nat
  top : Nat
  deriving DecidableEq

def Valid (r : Rectangle) : Prop :=
  r.layer < 256 ∧ r.datatype < 256 ∧ r.left < r.right ∧ r.bottom < r.top ∧
  r.right < 2147483648 ∧ r.top < 2147483648

def be32 (x : Nat) := [x / 16777216 % 256, x / 65536 % 256, x / 256 % 256, x % 256]

def word : List Nat → Nat
  | a :: b :: c :: d :: _ => 16777216 * a + 65536 * b + 256 * c + d
  | _ => 0

theorem big_endian {x : Nat} (h : x < 2147483648) : word (be32 x) = x := by
  change 16777216 * (x / 16777216 % 256) + 65536 * (x / 65536 % 256) +
    256 * (x / 256 % 256) + x % 256 = x
  omega

def boundary (r : Rectangle) : List Nat :=
  [0,4,8,0, 0,6,13,2,0,r.layer, 0,6,14,2,0,r.datatype, 0,44,16,3] ++
  be32 r.left ++ be32 r.bottom ++ be32 r.right ++ be32 r.bottom ++
  be32 r.right ++ be32 r.top ++ be32 r.left ++ be32 r.top ++
  be32 r.left ++ be32 r.bottom ++ [0,4,17,0]

theorem record_size (r : Rectangle) : (boundary r).length = 64 := by rfl

def fields (bs : List Nat) : Rectangle :=
  ⟨(bs.drop 9).headD 0, (bs.drop 15).headD 0, word ((bs.drop 20).take 4),
    word ((bs.drop 24).take 4), word ((bs.drop 28).take 4), word ((bs.drop 40).take 4)⟩

theorem record_fields (r : Rectangle) (ok : Valid r) : fields (boundary r) = r := by
  have layer : ((boundary r).drop 9).headD 0 = r.layer := by rfl
  have datatype : ((boundary r).drop 15).headD 0 = r.datatype := by rfl
  have left : ((boundary r).drop 20).take 4 = be32 r.left := by rfl
  have bottom : ((boundary r).drop 24).take 4 = be32 r.bottom := by rfl
  have right : ((boundary r).drop 28).take 4 = be32 r.right := by rfl
  have top : ((boundary r).drop 40).take 4 = be32 r.top := by rfl
  unfold Valid at ok
  rw [fields, layer, datatype, left, bottom, right, top]
  rw [big_endian (by omega), big_endian (by omega), big_endian (by omega), big_endian (by omega)]

def read : Nat → List Nat → Option (List Rectangle)
  | 0, bytes => if bytes = [] then some [] else none
  | n + 1, bytes => do
    let block := bytes.take 64
    let r := fields block
    guard (boundary r = block)
    return r :: (← read n (bytes.drop 64))

def records (xs : List Rectangle) : List Nat := xs.flatMap boundary

theorem records_size (xs : List Rectangle) : (records xs).length = 64 * xs.length := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    change (boundary r ++ records xs).length = _
    rw [List.length_append, record_size, ih, List.length_cons, Nat.mul_add, Nat.mul_one,
      Nat.add_comm 64]

theorem roundtrip (xs : List Rectangle) (valid : ∀ r ∈ xs, Valid r) :
    read xs.length (records xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    change read (xs.length + 1) (boundary r ++ records xs) = _
    have take : (boundary r ++ records xs).take 64 = boundary r := by
      rw [← record_size r, List.take_left]
    have drop : (boundary r ++ records xs).drop 64 = records xs := by
      rw [← record_size r, List.drop_left]
    rw [read]
    simp only [take, drop, record_fields _ (valid r (by simp)), ih (by grind)]
    simp [guard]

theorem strict {n : Nat} {bytes : List Nat} {xs : List Rectangle}
    (h : read n bytes = some xs) : records xs = bytes ∧ xs.length = n := by
  induction n generalizing bytes xs with
  | zero =>
    simp only [read] at h
    split at h
    · simp_all [records]
    · contradiction
  | succ n ih =>
    simp only [read, guard] at h
    split at h
    · next ok =>
      simp only [pure, Option.bind_some, bind] at h
      cases tail : read n (bytes.drop 64) with
      | none => simp [tail] at h
      | some ys =>
        obtain ⟨exactBytes, count⟩ := ih tail
        simp [tail] at h
        subst xs
        exact ⟨by change boundary _ ++ records ys = bytes
                  rw [ok, exactBytes, List.take_append_drop], by simp [count]⟩
    · simp [failure] at h

theorem stream_limit {xs : List Rectangle} (fits : xs.length ≤ 32768) :
    100 + (records xs).length + 8 ≤ 2097260 := by
  rw [records_size]
  omega

theorem reject_malformed {n : Nat} {bytes : List Nat} (bad : bytes.length ≠ 64*n) :
    read n bytes = none := by
  cases h : read n bytes with
  | none => rfl
  | some xs =>
    obtain ⟨exactBytes, count⟩ := strict h
    rw [← exactBytes, records_size, count] at bad
    contradiction

#print axioms pin_address
#print axioms pin_unique
#print axioms site_clearance
#print axioms track_clearance
#print axioms via_enclosure
#print axioms unique_track
#print axioms path_component
#print axioms to_trunk
#print axioms extraction
#print axioms no_open
#print axioms no_short
#print axioms lvs
#print axioms big_endian
#print axioms record_size
#print axioms record_fields
#print axioms records_size
#print axioms roundtrip
#print axioms strict
#print axioms stream_limit
#print axioms reject_malformed

end Sator.LayoutGeometry
