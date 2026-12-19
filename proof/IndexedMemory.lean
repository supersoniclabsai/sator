import Std

/-! Flat, owned rectangular stores. An index carries a bound. Each cell
    stores one natural, observed at its field's declared machine width. -/
namespace Sator.IndexedMemory

abbrev Row (k : Nat) := Fin k → Nat
abbrev Store (n k : Nat) := Fin n → Row k
abbrev Flat (n k : Nat) := Fin (n*k) → Nat

/-- Keep the field width attached until the next read. -/
def pack {w : Nat} (x : BitVec w) : Nat := x.toNat

@[simp, grind =] theorem read_pack {w : Nat} (x : BitVec w) :
    BitVec.ofNat w (pack x) = x := by
  rw [pack, BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable {n k : Nat}

theorem before_end (i : Fin n) (c : Fin k) :
    i.val * k + c.val < (i.val + 1) * k := by
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left c.isLt _

def address (i : Fin n) (c : Fin k) : Fin (n*k) :=
  ⟨i.val * k + c.val, Nat.lt_of_lt_of_le (before_end i c)
    (Nat.mul_le_mul_right k i.isLt)⟩

theorem earlier {i j : Fin n} (lt : i < j) (c d : Fin k) :
    address i c < address j d :=
  Nat.lt_of_lt_of_le (before_end i c)
    (Nat.le_trans (Nat.mul_le_mul_right k lt) (Nat.le_add_right _ _))

theorem eq_address (i j : Fin n) (c d : Fin k) :
    address i c = address j d ↔ i = j ∧ c = d := by
  constructor
  · intro h
    have eq : i = j := by
      by_cases hi : i < j
      · have : address i c < address j d := earlier hi c d
        omega
      by_cases hj : j < i
      · have : address j d < address i c := earlier hj d c
        omega
      omega
    subst j
    have z : i.val * k + c.val = i.val * k + d.val := congrArg Fin.val h
    exact ⟨rfl, Fin.ext (Nat.add_left_cancel z)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def rows (m : Flat n k) : Store n k := fun i c => m (address i c)

def patch (r : Row k) (c : Fin k) (v : Nat) : Row k :=
  fun d => if d = c then v else r d

def write (m : Store n k) (i : Fin n) (c : Fin k) (v : Nat) : Store n k :=
  fun j d => if j = i ∧ d = c then v else m j d

def put (m : Flat n k) (i : Fin n) (c : Fin k) (v : Nat) : Flat n k :=
  fun a => if a = address i c then v else m a

theorem put_ok (m : Flat n k) (i : Fin n) (c : Fin k) (v : Nat) :
    rows (put m i c v) = write (rows m) i c v := by
  funext j d
  simp only [rows, put, write, eq_address]

def columns (m : Flat n k) (i : Fin n) (r : Row k) (cs : List (Fin k)) :=
  cs.foldl (fun a c => put a i c (r c)) m

theorem columns_at (m : Flat n k) (i : Fin n) (r : Row k) (cs : List (Fin k))
    (x : Fin n) (y : Fin k) :
    rows (columns m i r cs) x y =
      if x = i ∧ y ∈ cs then r y else rows m x y := by
  induction cs generalizing m with
  | nil => simp [columns]
  | cons c cs ih =>
    change rows (columns (put m i c (r c)) i r cs) x y = _
    rw [ih, put_ok]
    by_cases hy : y = c
    · subst y
      by_cases hx : x = i <;> simp [write, hx]
    · simp [write, hy]

theorem row_at (m : Flat n k) (i : Fin n) (r : Row k) (x : Fin n) :
    rows (columns m i r (List.finRange k)) x =
      if x = i then r else rows m x := by
  funext c
  rw [columns_at]
  by_cases h : x = i <;> simp [h]

/-- Each row is read from the current flat store. The local computation
    finishes before any of its new cells is written back. -/
def sweep (f : Fin n → Row k → Row k) (m : Flat n k) (is : List (Fin n)) : Flat n k :=
  is.foldl (fun a i => columns a i (f i (rows a i)) (List.finRange k)) m

theorem sweep_at (f : Fin n → Row k → Row k) (m : Flat n k)
    (is : List (Fin n)) (fresh : is.Nodup) (x : Fin n) :
    rows (sweep f m is) x =
      if x ∈ is then f x (rows m x) else rows m x := by
  induction is generalizing m with
  | nil => simp [sweep]
  | cons i is ih =>
    obtain ⟨head, tail⟩ := List.nodup_cons.mp fresh
    change rows (sweep f (columns m i (f i (rows m i)) (List.finRange k)) is) x = _
    rw [ih _ tail, row_at]
    by_cases h : x = i
    · subst x
      simp [head]
    · simp [h]

theorem sweep_ok (f : Fin n → Row k → Row k) (m : Flat n k) :
    rows (sweep f m (List.finRange n)) = fun i => f i (rows m i) := by
  funext i
  rw [sweep_at _ _ _ (List.nodup_finRange _)]
  simp

inductive Cmd (n k : Nat) where
  | point (i : Fin n) (c : Fin k) (value : Store n k → Nat)
  | each (body : Fin n → Row k → Row k)

def step (m : Flat n k) : Cmd n k → Flat n k
  | .point i c v => put m i c (v (rows m))
  | .each body => sweep body m (List.finRange n)

def spec (m : Store n k) : Cmd n k → Store n k
  | .point i c v => write m i c (v m)
  | .each body => fun i => body i (m i)

def run (xs : List (Cmd n k)) (m : Flat n k) := xs.foldl step m
def model (xs : List (Cmd n k)) (m : Store n k) := xs.foldl spec m

theorem step_ok (m : Flat n k) (cmd : Cmd n k) :
    rows (step m cmd) = spec (rows m) cmd := by
  cases cmd with
  | point => exact put_ok _ _ _ _
  | each => exact sweep_ok _ _

theorem refines (xs : List (Cmd n k)) (m : Flat n k) :
    rows (run xs m) = model xs (rows m) := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih =>
    change rows (run xs (step m a)) = model xs (spec (rows m) a)
    rw [ih, step_ok]

def Keeps (allow : Fin n → Fin k → Prop) (a b : Store n k) : Prop :=
  ∀ i c, ¬allow i c → b i c = a i c

theorem complete {pre : Store n k → Prop}
    {post : Store n k → Store n k → Prop} {allow : Fin n → Fin k → Prop}
    (xs : List (Cmd n k)) (m : Flat n k) (h : pre (rows m))
    (frame : ∀ a, pre a → Keeps allow a (model xs a))
    (law : ∀ a, pre a → post a (model xs a)) :
    Keeps allow (rows m) (rows (run xs m)) ∧ post (rows m) (rows (run xs m)) := by
  rw [refines]
  exact ⟨frame _ h, law _ h⟩

#print axioms read_pack
#print axioms eq_address
#print axioms put_ok
#print axioms columns_at
#print axioms sweep_at
#print axioms sweep_ok
#print axioms refines
#print axioms complete
end Sator.IndexedMemory
