import Std

/-! Native file arguments and byte results under successful I/O.
    An exact read includes the check for EOF after the declared length. -/
namespace Sator.KernelBytes

abbrev Byte := BitVec 8
abbrev Word := BitVec 32

def limit := 32 * 1024 * 1024
def widen (b : Byte) : Word := BitVec.ofNat 32 b.toNat
def narrow (w : Word) : Byte := BitVec.ofNat 8 w.toNat

def read (declared : Nat) (contents : List Byte) : Option (List Word) :=
  if declared ≤ limit ∧ contents.length = declared then some (contents.map widen) else none

theorem read_exact {n : Nat} {bs : List Byte} {xs : List Word} :
    read n bs = some xs ↔ n ≤ limit ∧ bs.length = n ∧ xs = bs.map widen := by
  unfold read
  split
  · next h =>
    exact ⟨fun eq => ⟨h.1, h.2, (Option.some.inj eq).symm⟩,
      fun H => congrArg some H.2.2.symm⟩
  · next h =>
    exact ⟨by simp, fun H => False.elim (h ⟨H.1, H.2.1⟩)⟩

theorem storage {n : Nat} {bs : List Byte} {xs : List Word}
    (ok : read n bs = some xs) :
    xs.length = n ∧ n < 2 ^ 32 ∧ 4 * xs.length ≤ 128 * 1024 * 1024 := by
  obtain ⟨small, size, rfl⟩ := read_exact.mp ok
  rw [List.length_map, size]
  unfold limit at small
  omega

theorem widen_value (b : Byte) : (widen b).toNat = b.toNat := by
  have h := b.isLt
  simp only [widen, BitVec.toNat_ofNat]
  omega

theorem narrow_widen (b : Byte) : narrow (widen b) = b := by
  rw [narrow, widen_value, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem widen_narrow (x : Word) (ok : x.toNat < 256) : widen (narrow x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [widen_value, narrow, BitVec.toNat_ofNat]
  omega

def publish (xs : List Word) : Option (List Byte) :=
  if xs ≠ [] ∧ ∀ x ∈ xs, x.toNat < 256 then some (xs.map narrow) else none

theorem success {xs : List Word} {bs : List Byte} :
    publish xs = some bs ↔
      xs ≠ [] ∧ (∀ x ∈ xs, x.toNat < 256) ∧ bs = xs.map narrow := by
  unfold publish
  split
  · next h =>
    exact ⟨fun eq => ⟨h.1, h.2, (Option.some.inj eq).symm⟩,
      fun H => congrArg some H.2.2.symm⟩
  · next h =>
    exact ⟨by simp, fun H => False.elim (h ⟨H.1, H.2.1⟩)⟩

theorem empty : publish [] = none := by simp [publish]

theorem reject {xs : List Word} {bad : Word} (mem : bad ∈ xs) (large : 256 ≤ bad.toNat) :
    publish xs = none := by
  have h : ¬ (∀ x ∈ xs, x.toNat < 256) := fun ok => Nat.not_lt.mpr large (ok bad mem)
  simp [publish, h]

theorem exact {xs : List Word} {bs : List Byte} (ok : publish xs = some bs) :
    bs.length = xs.length ∧ bs.map widen = xs := by
  obtain ⟨_, valid, rfl⟩ := success.mp ok
  refine ⟨List.length_map _, ?_⟩
  rw [List.map_map]
  calc
    _ = xs.map id := List.map_congr_left fun w hw => widen_narrow w (valid w hw)
    _ = xs := List.map_id _

theorem roundtrip {n : Nat} {bs : List Byte} {xs : List Word}
    (ok : read n bs = some xs) (nonempty : bs ≠ []) : publish xs = some bs := by
  obtain ⟨_, _, rfl⟩ := read_exact.mp ok
  apply success.mpr
  refine ⟨by simpa using nonempty, ?_, ?_⟩
  · intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    rw [widen_value]
    exact b.isLt
  · simp [List.map_map, Function.comp_def, narrow_widen]

theorem chunks {xs : List Word} {bs : List Byte} {blocks : List (List Word)}
    (ok : publish xs = some bs) (ordered : blocks.flatten = xs) :
    blocks.flatMap (List.map narrow) = bs := by
  rw [(success.mp ok).2.2, ← ordered]
  clear ordered
  induction blocks with
  | nil => rfl
  | cons block rest ih => rw [List.flatMap_cons, ih, List.flatten_cons, List.map_append]

theorem offset {count i : Nat} (small : count ≤ 32768) (live : i < count) :
    i + 1 ≤ count ∧ i < 32768 := by omega

-- A missing name can become a complete file on a successful write.
-- An existing name is never opened for writing.
def create (old : Option (List Byte)) (xs : List Word) : Option (List Byte) :=
  match old with
  | some bs => some bs
  | none => publish xs

theorem preserve (old : List Byte) (xs : List Word) :
    create (some old) xs = some old := rfl

theorem unpublished {xs : List Word} (bad : publish xs = none) :
    create none xs = none := bad

end Sator.KernelBytes
