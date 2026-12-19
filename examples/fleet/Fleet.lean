import Std

/-! Mathematical model of the 3D grid, reserve and tariff. All measures
are natural numbers. The theorems bound intermediate values in the valid
domain, before transport and before applying an unsigned word encoding. -/
namespace Fleet

def gap (a b : Nat) := if a < b then b - a else a - b

def squared (dx dy dz : Nat) := dx * dx + dy * dy + dz * dz

def distance (x y z u v w : Nat) :=
  squared (gap x u) (gap y v) (gap z w)

def effort (dx dy dz load : Nat) := dx + dy + 3 * dz + 2 * load

def ready (e range : Nat) : Bool := decide (e + 1500 ≤ range)

def fare (e stops : Nat) (rush : Bool) :=
  590 + 2 * e + 45 * stops + (if 4 < stops then 125 else 0) + (if rush then 400 else 0)

theorem gap_symmetric (a b : Nat) : gap a b = gap b a := by
  unfold gap
  split <;> split <;> omega

theorem gap_bound {a b : Nat} (ha : a ≤ 10000) (hb : b ≤ 10000) :
    gap a b ≤ 10000 := by
  unfold gap
  split <;> omega

theorem gap_exact (a b : Nat) : gap a b = 0 ↔ a = b := by
  unfold gap
  split <;> omega

theorem distance_symmetric (x y z u v w : Nat) :
    distance x y z u v w = distance u v w x y z := by
  unfold distance
  rw [gap_symmetric x, gap_symmetric y, gap_symmetric z]

theorem distance_zero (x y z u v w : Nat) :
    distance x y z u v w = 0 ↔ x = u ∧ y = v ∧ z = w := by
  simp [distance, squared, Nat.add_eq_zero_iff, Nat.mul_eq_zero, gap_exact, and_assoc]

theorem distance_bound {x y z u v w : Nat}
    (hx : x ≤ 10000) (hy : y ≤ 10000) (hz : z ≤ 10000)
    (hu : u ≤ 10000) (hv : v ≤ 10000) (hw : w ≤ 10000) :
    distance x y z u v w ≤ 300000000 := by
  have ax := gap_bound hx hu
  have ay := gap_bound hy hv
  have az := gap_bound hz hw
  have xx := Nat.mul_le_mul ax ax
  have yy := Nat.mul_le_mul ay ay
  have zz := Nat.mul_le_mul az az
  unfold distance squared
  omega

theorem effort_bound {dx dy dz load : Nat}
    (hx : dx ≤ 10000) (hy : dy ≤ 10000) (hz : dz ≤ 10000) (hl : load ≤ 5000) :
    effort dx dy dz load ≤ 60000 := by
  unfold effort
  omega

theorem ready_reserve (e range : Nat) :
    ready e range = true ↔ e ≤ range ∧ 1500 ≤ range - e := by
  simp only [ready, decide_eq_true_eq]
  omega

theorem ready_monotone {e r s : Nat} (h : ready e r = true) (hrs : r ≤ s) :
    ready e s = true := by
  simp only [ready, decide_eq_true_eq] at *
  omega

theorem rush_delta (e stops : Nat) : fare e stops true = fare e stops false + 400 := by
  simp [fare]

theorem fifth_stop (e : Nat) (rush : Bool) :
    fare e 5 rush = fare e 4 rush + 170 := by
  simp [fare] <;> omega

theorem fare_bound {e stops : Nat} (he : e ≤ 60000) (hs : stops ≤ 12) (rush : Bool) :
    590 ≤ fare e stops rush ∧ fare e stops rush ≤ 121655 := by
  cases rush <;> simp [fare] <;> split <;> omega

theorem fits_word {d e stops : Nat}
    (hd : d ≤ 300000000) (he : e ≤ 60000) (hs : stops ≤ 12) (rush : Bool) :
    d % (2^32) = d ∧ (e + 1500) % (2^32) = e + 1500 ∧
    fare e stops rush % (2^32) = fare e stops rush := by
  have hf := (fare_bound he hs rush).2
  exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩

#print axioms distance_bound
#print axioms distance_zero
#print axioms ready_reserve
#print axioms rush_delta
#print axioms fifth_stop
#print axioms fits_word
end Fleet
