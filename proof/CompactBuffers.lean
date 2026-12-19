import Std

/-! Simulate virtual word buffers in per-thread shared bits and unsigned local halfwords.
The checked emitter is responsible for supplying the write bounds and layouts. -/
namespace Sator.CompactBuffers

abbrev W := BitVec 32

def fits (width : Nat) (x : W) : Prop := x.toNat < 2^width

theorem literal {width k : Nat} (ok : k < 2^width) : fits width (BitVec.ofNat 32 k) := by
  unfold fits
  rw [BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ok

theorem selection {w : Nat} {a b : W} (yes : fits w a) (no : fits w b) (c : Bool) :
    fits w (if c then a else b) := by split <;> assumption

theorem join {a b : Nat} {x : W} (ok : fits a x ∨ fits b x) : fits (max a b) x := by
  unfold fits at *
  rcases ok with h | h
  · exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..))
  · exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))

theorem previous_index {n : Nat} {i : W} (privateView : n ≤ 8192) (success : i.toNat < n) :
    fits 16 i := by unfold fits; omega

theorem bit_cases {v : W} (h : fits 1 v) : v = 0 ∨ v = 1 := by
  unfold fits at h
  by_cases zero : v.toNat = 0
  · exact Or.inl (BitVec.eq_of_toNat_eq (by simp [zero]))
  · exact Or.inr (BitVec.eq_of_toNat_eq (by simp; omega))

def groups (n : Nat) := (n + 31) / 32

def slot (base t i : Nat) := (base + i / 32) * 128 + t

theorem selected (i : W) :
    (i >>> 5).toNat = i.toNat / 32 ∧ (i &&& 31).toNat = i.toNat % 32 := by
  constructor
  · rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  · rw [BitVec.toNat_and,show (31 : W).toNat = 2^5 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod ..

theorem coverage {i n : Nat} (valid : i < n) :
    i/32 < groups n ∧ i%32 < 32 ∧ i/32*32 + i%32 = i := by
  unfold groups
  omega

theorem bounded {base t i n : Nat} (frame : base + groups n ≤ 32)
    (lane : t < 128) (live : i < n) :
    4 * slot base t i + 3 < 16384 ∧
    4 * slot base t i = 512 * base + 4 * t + 512 * (i/32) := by
  unfold slot groups at *
  omega

theorem other_lane {a b t u i j : Nat} (x : t < 128) (y : u < 128) (h : t ≠ u) :
    slot a t i ≠ slot b u j := by unfold slot; omega

theorem other_view {a b t u i j n : Nat} (x : t < 128) (live : i < n)
    (separate : a + groups n ≤ b) : slot a t i < slot b u j := by
  unfold slot groups at *
  omega

theorem unique {a t i j : Nat} (same : slot a t i = slot a t j)
    (bit : i%32 = j%32) : i = j := by unfold slot at *; omega

def extract (x : W) (b : Nat) : W := if x.getLsbD b then 1 else 0

def insert (x v : W) (b : Nat) : W :=
  let mask := BitVec.twoPow 32 b
  (x &&& ~~~mask) ||| if v.getLsbD 0 then mask else 0

theorem same_bit (x v : W) {b : Nat} (pos : b < 32) (value : fits 1 v) :
    extract (insert x v b) b = v := by
  rcases bit_cases value with rfl | rfl <;> simp [insert,extract,pos]

theorem other_bit (x v : W) {b c : Nat} (pos : c < 32) (neq : b ≠ c) :
    extract (insert x v b) c = extract x c := by
  unfold insert extract
  cases v.getLsbD 0 <;> simp [pos,Ne.symm neq]

def repeatBit (x : W) : W := if x = 0 then 0 else BitVec.allOnes 32

theorem broadcast {x : W} (h : fits 1 x) : -x = repeatBit x := by
  rcases bit_cases h with rfl | rfl <;> decide

theorem initial_bit {x : W} (v : fits 1 x) {b : Nat} (pos : b < 32) :
    extract (repeatBit x) b = x := by
  rcases bit_cases v with rfl | rfl
  · simp [repeatBit,extract]
  · unfold repeatBit extract
    rw [ite_eq_right (by decide : (1 : W) ≠ 0),BitVec.getLsbD_allOnes]
    simp [pos]

abbrev Bits := Nat → W

def load (a t : Nat) (m : Bits) (i : Nat) : W :=
  extract (m (slot a t i)) (i%32)

def store (a t : Nat) (m : Bits) (i : Nat) (v : W) : Bits :=
  fun s => if s = slot a t i then insert (m s) v (i%32) else m s

theorem packed_store (a t : Nat) (m : Bits) (i j : Nat) {v : W} (ok : fits 1 v) :
    load a t (store a t m i v) j = if j = i then v else load a t m j := by
  unfold load store
  by_cases eq : j = i
  · subst j
    simp [same_bit _ _ (by omega : i%32 < 32) ok]
  · by_cases s : slot a t j = slot a t i
    · have different : i%32 ≠ j%32 := fun h => eq (unique s h.symm)
      simp only [s, ↓reduceIte, eq, other_bit _ _ (by omega : j%32 < 32) different]
    · simp [eq,s]

theorem untouched (a t : Nat) (m : Bits) (i s : Nat) (v : W) (h : s ≠ slot a t i) :
    store a t m i v s = m s := by simp [store,h]

theorem local_half {n i : Nat} (live : i < n) (frame : n ≤ 8192) :
    i/2 < (n+1)/2 ∧ 2*i + 1 < 4*((n+1)/2) ∧ 2*i + 1 < 2^32 := by omega

theorem half_roundtrip {v : W} (fits16 : fits 16 v) :
    (v.setWidth 16).setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth,Nat.mod_eq_of_lt fits16]

def pair (v : W) : W := v.setWidth 16 ++ v.setWidth 16

theorem initial_halves {v : W} (ok : fits 16 v) :
    ((pair v).extractLsb' 0 16).setWidth 32 = v ∧
    ((pair v).extractLsb' 16 16).setWidth 32 = v := by
  unfold pair
  rw [BitVec.extractLsb'_append_eq_right,BitVec.extractLsb'_append_eq_left,half_roundtrip ok]
  exact ⟨rfl,rfl⟩

theorem repeat_half {v : W} (ok : fits 16 v) :
    ((v * 65537).extractLsb' 0 16).setWidth 32 = v ∧
    ((v * 65537).extractLsb' 16 16).setWidth 32 = v := by
  unfold fits at ok
  constructor <;> apply BitVec.eq_of_toNat_eq <;> unfold BitVec.extractLsb' <;>
    rw [BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_ofNat,
      BitVec.toNat_mul, show (65537 : W).toNat = 65537 by decide,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : v.toNat * 65537 < 2^32)]
  · omega
  · rw [show v.toNat * 65537 / 2^16 = v.toNat by omega, Nat.mod_eq_of_lt ok]

abbrev Halves := Nat → BitVec 16

def readHalf (m : Halves) (i : Nat) := (m i).setWidth 32

def writeHalf (m : Halves) (i : Nat) (v : W) : Halves :=
  fun j => if j = i then v.setWidth 16 else m j

theorem half_store (m : Halves) (i j : Nat) {v : W} (ok : fits 16 v) :
    readHalf (writeHalf m i v) j = if j = i then v else readHalf m j := by
  by_cases h : j = i <;> simp [h,readHalf,writeHalf,half_roundtrip ok]

/-- Sequential effects. The first invalid index terminates the lane with status one. -/
abbrev Write := Nat × W

def run (put : α → Nat → W → α) (n : Nat) : List Write → α → Except Nat α
  | [], m => .ok m
  | (i,v)::tail, m =>
    if i < n then run put n tail (put m i v) else .error 1

def read (get : α → Nat → W) (n : Nat) (i : Nat) : Except Nat α → Except Nat W
  | .error status => .error status
  | .ok m => if i < n then .ok (get m i) else .error 1

def update (m : Bits) (i : Nat) (v : W) : Bits := fun j => if j = i then v else m j

theorem trace (get : α → Nat → W) (put : α → Nat → W → α)
    (width : Nat) (step : ∀ m i j v, fits width v →
      get (put m i v) j = if j = i then v else get m j)
    (n : Nat) (xs : List Write) (valid : ∀ w ∈ xs, fits width w.2)
    (m : α) (q : Nat) :
    read get n q (run put n xs m) =
      read id n q (run update n xs (get m)) := by
  induction xs generalizing m with
  | nil => rfl
  | cons hd tail ih =>
    rcases hd with ⟨i,v⟩
    have fitsV : fits width v := valid (i,v) (by simp)
    have rest : ∀ w ∈ tail, fits width w.2 :=
      fun w h => valid w (List.mem_cons_of_mem _ h)
    simp only [run]
    split
    · rw [ih rest, show get (put m i v) = update (get m) i v from
        funext (fun j => step m i j v fitsV)]
    · rfl

theorem shared_trace (a t n : Nat) (xs : List Write) (valid : ∀ w ∈ xs, fits 1 w.2)
    (m : Bits) (q : Nat) :
    read (load a t) n q (run (store a t) n xs m) =
      read id n q (run update n xs (load a t m)) :=
  trace (load a t) (store a t) 1 (fun mem i j _ h => packed_store a t mem i j h)
    n xs valid m q

theorem local_trace (n : Nat) (xs : List Write) (valid : ∀ w ∈ xs, fits 16 w.2)
    (m : Halves) (q : Nat) :
    read readHalf n q (run writeHalf n xs m) =
      read id n q (run update n xs (readHalf m)) :=
  trace readHalf writeHalf 16 (fun mem i j _ h => half_store mem i j h)
    n xs valid m q

theorem bad_write (put : α → Nat → W → α) (m : α) (n i : Nat) (v : W)
    (tail : List Write) (bad : n ≤ i) :
    run put n ((i,v)::tail) m = .error 1 := by simp [run,Nat.not_lt_of_le bad]

theorem bad_read (get : α → Nat → W) (m : α) (n i : Nat) (bad : n ≤ i) :
    read get n i (.ok m) = .error 1 := by simp [read,Nat.not_lt_of_le bad]

theorem maximum_index {n : Nat} (frame : n ≤ 8192) : n ≤ (BitVec.allOnes 32).toNat := by
  rw [BitVec.toNat_allOnes]
  omega

#print axioms literal
#print axioms selection
#print axioms join
#print axioms previous_index
#print axioms bit_cases
#print axioms selected
#print axioms coverage
#print axioms bounded
#print axioms other_lane
#print axioms other_view
#print axioms unique
#print axioms same_bit
#print axioms other_bit
#print axioms broadcast
#print axioms initial_bit
#print axioms packed_store
#print axioms untouched
#print axioms local_half
#print axioms half_roundtrip
#print axioms initial_halves
#print axioms repeat_half
#print axioms half_store
#print axioms trace
#print axioms shared_trace
#print axioms local_trace
#print axioms bad_write
#print axioms bad_read
#print axioms maximum_index
end Sator.CompactBuffers
