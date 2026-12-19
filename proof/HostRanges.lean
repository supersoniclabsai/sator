import Std

/-! A guarded host loop keeps the source order of reads, updates and failures.
The bound uses a word-sized coefficient and an independent displacement. -/
namespace Sator.HostRanges

abbrev U := 2^32
abbrev Size := 2^64
abbrev W := BitVec 32
abbrev Memory := Nat → W

def index (x stride offset : Nat) : Nat :=
  ((x * stride) % U + offset) % U

def bound (n s d : Nat) : Nat := n * s + d

theorem forward {i n : Nat} (live : i < n) : i ≤ n := Nat.le_of_lt live

theorem reverse {i n : Nat} (word : n < U) (live : i < n) :
    (n + U - i) % U = n - i ∧ 0 < n-i ∧ n-i ≤ n := by
  have eq : n+U-i = (n-i)+U := by omega
  rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : n-i < U)]
  omega

theorem no_wrap {n s d : Nat} (a : n < U) (b : s < U) (c : d < U) :
    bound n s d < Size := by
  have x : n ≤ U-1 := by omega
  have y : s ≤ U-1 := by omega
  have prod := Nat.mul_le_mul x y
  unfold bound Size
  unfold U at *
  omega

theorem wide {n s d : Nat} (a : n < U) (b : s < U) (c : d < U) :
    ((n * s) % Size + d) % Size = bound n s d := by
  have h := no_wrap a b c
  unfold bound at *
  rw [Nat.mod_eq_of_lt (by omega : n*s < Size),Nat.mod_eq_of_lt h]

theorem upper {x n stride s offset d : Nat}
    (value : x ≤ n) (step : stride ≤ s) (delta : offset ≤ d) :
    index x stride offset ≤ bound n s d := by
  have prod := Nat.mul_le_mul value step
  exact Nat.le_trans (Nat.mod_le _ _)
    (Nat.add_le_add (Nat.le_trans (Nat.mod_le _ _) prod) delta)

theorem checked {x n stride s offset d length : Nat}
    (value : x ≤ n) (step : stride ≤ s) (delta : offset ≤ d)
    (guard : bound n s d < length) : index x stride offset < length :=
  Nat.lt_of_le_of_lt (upper value step delta) guard

theorem next {i n : Nat} (word : n < U) (live : i < n) :
    (i+1)%U = i+1 := Nat.mod_eq_of_lt (by omega)

structure Address where
  x : Nat
  stride : Nat
  offset : Nat

def Address.atIndex (q : Address) := index q.x q.stride q.offset

def covered (n s d : Nat) (q : Address) :=
  q.x ≤ n ∧ q.stride ≤ s ∧ q.offset ≤ d

inductive Op where
  | read (a : Address)
  | write (a : Address) (value : W)
  | fail (code : Nat)

def legal (n s d : Nat) : Op → Prop
  | .read a | .write a _ => covered n s d a
  | .fail _ => True

def put (m : Memory) (i : Nat) (v : W) : Memory :=
  fun j => if i = j then v else m j

inductive Error where
  | badIndex (i : Nat)
  | earlier (code : Nat)

def run (checks : Bool) (length : Nat) : List Op → Memory → List W → Except Error (Memory × List W)
  | [], m, seen => .ok (m, seen)
  | .fail code :: _, _, _ => .error (.earlier code)
  | .read a :: rest, m, seen =>
    if checks = true ∧ length ≤ a.atIndex then .error (.badIndex a.atIndex)
    else run checks length rest m (m a.atIndex :: seen)
  | .write a v :: rest, m, seen =>
    if checks = true ∧ length ≤ a.atIndex then .error (.badIndex a.atIndex)
    else run checks length rest (put m a.atIndex v) seen

theorem same_trace {n s d length : Nat} (guard : bound n s d < length)
    (ops : List Op) (ok : ∀ act ∈ ops, legal n s d act) (m : Memory) (seen : List W) :
    run false length ops m seen = run true length ops m seen := by
  induction ops generalizing m seen with
  | nil => rfl
  | cons op tail ih =>
    have now := ok op (by simp)
    have rest : ∀ act ∈ tail, legal n s d act :=
      fun a h => ok a (List.mem_cons_of_mem _ h)
    cases op with
    | fail => rfl
    | read a | write a _ =>
      change covered n s d a at now
      have safe : a.atIndex < length := checked now.1 now.2.1 now.2.2 guard
      simp [run,Nat.not_le_of_lt safe,ih rest]

def guarded (n s d length : Nat) (ops : List Op) (m : Memory) :=
  if ((n*s)%Size+d)%Size < length then run false length ops m []
  else run true length ops m []

theorem equivalent {n s d length : Nat} (a : n < U) (b : s < U) (c : d < U)
    (ops : List Op) (ok : ∀ act ∈ ops, legal n s d act) (m : Memory) :
    guarded n s d length ops m = run true length ops m [] := by
  unfold guarded
  rw [wide a b c]
  split
  · exact same_trace (by assumption) ops ok m []
  · rfl

theorem inconclusive {n s d length : Nat} (a : n < U) (b : s < U) (c : d < U)
    (large : length ≤ bound n s d) (ops : List Op) (m : Memory) :
    guarded n s d length ops m = run true length ops m [] := by
  simp [guarded,wide a b c,Nat.not_lt_of_le large]

theorem empty (s d length : Nat) (m : Memory) :
    guarded 0 s d length [] m = .ok (m, []) := by simp [guarded,run]

theorem repeated (a : Address) (v : W) (m : Memory) {length : Nat}
    (ok : a.atIndex < length) :
    run true length [.write a v,.read a] m [] =
      .ok (put m a.atIndex v,[v]) := by
  simp [run, Nat.not_le_of_lt ok, put]

theorem original_failure {length : Nat} (a : Address) (v : W) (m : Memory) (code : Nat) :
    run true length [.fail code,.write a v] m [] = .error (.earlier code) := rfl

#print axioms forward
#print axioms reverse
#print axioms no_wrap
#print axioms wide
#print axioms upper
#print axioms checked
#print axioms next
#print axioms same_trace
#print axioms equivalent
#print axioms inconclusive
#print axioms empty
#print axioms repeated
#print axioms original_failure
end Sator.HostRanges
