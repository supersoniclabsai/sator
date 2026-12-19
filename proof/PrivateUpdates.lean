import Std

/-! Checked independent U32 increments inside a single private frame. -/
namespace Sator.PrivateUpdates

abbrev Word := BitVec 32
abbrev Mem := Nat → Word
abbrev Inc := Nat × Word

def put (m : Mem) (a : Nat) (v : Word) : Mem :=
  fun i => if i = a then v else m i

def step (k n : Nat) : List Inc → Mem → Option Mem
  | [], m => some m
  | (d, v) :: rest, m =>
    let a := (k+d) % 2^32
    if a < n then step k n rest (put m a (m a + v)) else none

def preload (k : Nat) (old : Mem) : List Inc → Mem → Mem
  | [], m => m
  | (d, v) :: rest, m =>
    preload k old rest (put m (k+d) (old (k+d) + v))

def allFit (k n : Nat) (xs : List Inc) :=
  ∀ d ∈ xs.map Prod.fst, (k+d) % 2^32 < n

theorem failed (k n : Nat) (xs : List Inc) (m : Mem) :
    step k n xs m = none ↔ ¬allFit k n xs := by
  induction xs generalizing m with
  | nil => simp [step, allFit]
  | cons head tail ih =>
    rcases head with ⟨d, v⟩
    simp only [step]
    split
    · rw [ih]
      simp_all [allFit]
    · simp_all [allFit]
      intro h
      omega

theorem endpoints {k n limit : Nat} {xs : List Inc}
    (word : k < 2^32) (frame : n ≤ 8192) (small : limit ≤ 65535)
    (zero : 0 ∈ xs.map Prod.fst) (last : limit ∈ xs.map Prod.fst)
    (upper : ∀ d ∈ xs.map Prod.fst, d ≤ limit) :
    allFit k n xs ↔ k < n ∧ (k+limit) % 2^32 < n := by
  constructor
  · intro h
    have a := h 0 zero
    rw [Nat.add_zero, Nat.mod_eq_of_lt word] at a
    exact ⟨a,h _ last⟩
  · rintro ⟨a,b⟩ d hd
    have := upper d hd
    rw [Nat.mod_eq_of_lt (by omega : k + limit < 2^32)] at b
    rw [Nat.mod_eq_of_lt (by omega : k + d < 2^32)]
    omega

theorem success {k n : Nat} {xs : List Inc} {old m : Mem}
    (one : (xs.map Prod.fst).Nodup)
    (fits : ∀ d ∈ xs.map Prod.fst, k + d < n)
    (frame : n ≤ 8192)
    (same : ∀ d ∈ xs.map Prod.fst, m (k+d) = old (k+d)) :
    step k n xs m = some (preload k old xs m) := by
  induction xs generalizing m with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨d,v⟩
    simp only [List.map_cons, List.nodup_cons] at one fits same
    have valid := fits d (by simp)
    simp only [step, preload, Nat.mod_eq_of_lt (by omega : k + d < 2^32),
      ite_eq_left valid, same d (by simp)]
    apply ih one.2 (fun e h => fits e (List.mem_cons_of_mem _ h))
    intro e h
    have diff : e ≠ d := by
      intro eq
      exact one.1 (eq ▸ h)
    simp [put,diff,same e (List.mem_cons_of_mem _ h)]

theorem schedule {k n limit : Nat} {xs : List Inc}
    (word : k < 2^32) (frame : n ≤ 8192) (small : limit ≤ 65535)
    (zero : 0 ∈ xs.map Prod.fst) (last : limit ∈ xs.map Prod.fst)
    (upper : ∀ d ∈ xs.map Prod.fst, d ≤ limit)
    (one : (xs.map Prod.fst).Nodup) (m : Mem) :
    step k n xs m =
      if k < n ∧ (k+limit) % 2^32 < n then some (preload k m xs m) else none := by
  split
  · rename_i ok
    apply success one _ frame (fun _ _ => rfl)
    intro d h
    have := upper d h
    have fit := ok.2
    rw [Nat.mod_eq_of_lt (by omega : k + limit < 2^32)] at fit
    omega
  · exact (failed k n xs m).mpr
      (mt (endpoints word frame small zero last upper).mp (by assumption))

theorem address (base k d : Nat) :
    base + 4 * (k+d) = base + 4*k + d*4 := by omega

theorem vector_loop {i n : Nat} (large : 128 < n) (bound : n ≤ 8192)
    (live : i < n/4) :
    0 < n/4 ∧ i+1 < 2^32 ∧ i*16+15 < n*4 ∧
    (¬ i+1 < n/4 ↔ i+1 = n/4) := by omega

#print axioms failed
#print axioms endpoints
#print axioms success
#print axioms schedule
#print axioms address
#print axioms vector_loop
end Sator.PrivateUpdates
