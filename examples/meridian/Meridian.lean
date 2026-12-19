import Std

namespace Sator.Meridian

def address (w x y : Nat) := y*w + x

theorem valid {w h x y : Nat} (hx : x < w) (hy : y < h) : address w x y < h*w := by
  have row := Nat.mul_le_mul_right w hy
  rw [Nat.succ_mul] at row
  unfold address
  omega

theorem coordinates {w h i : Nat} (nonzero : 0 < w) (live : i < h*w) :
    i%w < w ∧ i/w < h ∧ address w (i%w) (i/w) = i := by
  exact ⟨Nat.mod_lt _ nonzero, (Nat.div_lt_iff_lt_mul nonzero).mpr live, Nat.div_add_mod' i w⟩

theorem unique {w x y a b : Nat} (hx : x < w) (ha : a < w)
    (same : address w x y = address w a b) : x = a ∧ y = b := by
  have row : y = b := by
    have before {i j c d : Nat} (lt : i < j) (inside : c < w) :
        address w c i < address w d j := by
      have h := Nat.mul_le_mul_right w lt
      rw [Nat.succ_mul] at h
      unfold address
      omega
    by_cases lt : y < b
    · exact False.elim ((Nat.ne_of_lt (before lt hx)) same)
    by_cases gt : b < y
    · exact False.elim ((Nat.ne_of_lt (before gt ha)) same.symm)
    omega
  subst b
  exact ⟨Nat.add_left_cancel same, rfl⟩

theorem fits {w h : Nat} (wide : w ≤ 4096) (tall : h ≤ 2304) :
    w*h < 2^32 ∧ 4*(w*h) < 2^32 := by
  have cap := Nat.mul_le_mul wide tall
  omega

theorem cycle (frame : Nat) : (frame + 360) % 360 = frame % 360 := by omega

abbrev Byte := Fin 256

def rgba (r g b : Byte) := r.val + 256 * (g.val + 256 * (b.val + 256*255))

theorem bytes (r g b : Byte) :
    let w := rgba r g b
    w < 2^32 ∧ w%256 = r.val ∧ w/256%256 = g.val ∧
      w/65536%256 = b.val ∧ w/16777216 = 255 := by
  unfold rgba
  dsimp only
  omega

#print axioms valid
#print axioms coordinates
#print axioms unique
#print axioms fits
#print axioms cycle
#print axioms bytes
end Sator.Meridian
