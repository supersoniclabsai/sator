import Std

/-!
Finite acyclic scalar nets. Every use owns a leaf of a duplicator spine.
A bundle is the ordered list of those leaves for one producer. Consuming
the next occurrence removes its leaf, including when operands alias.
-/

namespace Sator.Mir

abbrev W := BitVec 32
abbrev Wire := Nat
abbrev Values := Wire → W
abbrev Ports := Wire → List W

def put {α : Type} (ρ : Wire → α) (i : Wire) (v : α) : Wire → α :=
  fun j => if j = i then v else ρ j

inductive Op where
  | add | sub | mul | band | bor | xor | eq | ne | lt | le | gt | ge
  deriving DecidableEq

def Op.exec : Op → W → W → W
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .band, a, b => a &&& b
  | .bor, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .eq, a, b => if a = b then 1 else 0
  | .ne, a, b => if a ≠ b then 1 else 0
  | .lt, a, b => if a < b then 1 else 0
  | .le, a, b => if a ≤ b then 1 else 0
  | .gt, a, b => if b < a then 1 else 0
  | .ge, a, b => if b ≤ a then 1 else 0

def mux (c yes no : W) : W := if c = 1 then yes else no

inductive Gate where
  | literal (value : W)
  | binary (op : Op) (a b : Wire)
  | select (c yes no : Wire)

def Gate.inputs : Gate → List Wire
  | .literal _ => []
  | .binary _ a b => [a, b]
  | .select c y n => [c, y, n]

def Gate.eval (ρ : Values) : Gate → W
  | .literal w => w
  | .binary op a b => op.exec (ρ a) (ρ b)
  | .select c y n => mux (ρ c) (ρ y) (ρ n)

inductive Net where
  | output (i : Wire)
  | step (i : Wire) (g : Gate) (rest : Net)

/-- Free leaves of the open net in consumption order. -/
def Net.demand : Net → List Wire
  | .output i => [i]
  | .step i g k => g.inputs ++ k.demand.filter (· != i)

def Net.eval (ρ : Values) : Net → W
  | .output i => ρ i
  | .step i g k => k.eval (put ρ i (g.eval ρ))

/-! ## Scalar interaction rules -/

def erase (_ : W) : List W := []

def dup (w : W) : W × W := (w, w)

/-- Zero uses force erasure, one needs just a wire, the rest use binary copies. -/
def fan : Nat → W → List W
  | 0, w => erase w
  | 1, w => [w]
  | n + 2, w => (dup w).1 :: fan (n + 1) (dup w).2

theorem fan_spec (n : Nat) (w : W) : fan n w = List.replicate n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => exact congrArg (w :: ·) ih

/-- The right input becomes principal only after the left has been captured. -/
structure Right where
  op : Op
  left : W

def meetLeft (a : W) (op : Op) : Right := ⟨op, a⟩

def meetRight (b : W) (r : Right) : W := r.op.exec r.left b

theorem fuse_binary (o : Op) (a b : W) :
    meetRight b (meetLeft a o) = o.exec a b := rfl

def switch (c y n : W) : W × List W :=
  if c = 1 then (y, erase n) else (n, erase y)

theorem switch_spec (c y n : W) : switch c y n = (mux c y n, []) := by
  unfold switch mux
  split <;> rfl

def supply (ρ : Values) (xs : List Wire) : Ports := fun i => fan (xs.count i) (ρ i)

def take (p : Ports) (i : Wire) : Option (W × Ports) :=
  match p i with
  | [] => none
  | w :: ws => some (w, put p i ws)

theorem take_supply (ρ : Values) (i : Wire) (xs : List Wire) :
    take (supply ρ (i :: xs)) i = some (ρ i, supply ρ xs) := by
  have h : supply ρ (i :: xs) i = ρ i :: supply ρ xs i := by
    simp only [supply, fan_spec, List.count_cons_self, List.replicate_succ]
  have change : put (supply ρ (i :: xs)) i (supply ρ xs i) = supply ρ xs := by
    funext j
    by_cases e : j = i
    · subst j
      simp [put]
    · simp [put, e, supply, List.count_cons_of_ne (Ne.symm e)]
  simp [take, h, change]

def interact (p : Ports) (g : Gate) : Option (W × Ports) := do
  match g with
  | .literal w => return (w, p)
  | .binary op a b =>
    let (x, p) ← take p a
    let r := meetLeft x op
    let (y, p) ← take p b
    return (meetRight y r, p)
  | .select c y n =>
    let (cond, p) ← take p c
    let (yes, p) ← take p y
    let (no, p) ← take p n
    let (value, dropped) := switch cond yes no
    if dropped.isEmpty then return (value, p) else none

theorem interact_spec (g : Gate) (ρ : Values) (xs : List Wire) :
    interact (supply ρ (g.inputs ++ xs)) g = some (g.eval ρ, supply ρ xs) := by
  cases g <;> simp [interact, Gate.inputs, Gate.eval, take_supply, fuse_binary, switch_spec]

theorem free_before_publish (ρ : Values) (i : Wire) (xs : List Wire) :
    supply ρ (xs.filter (· != i)) i = [] := by
  have h : i ∉ xs.filter (· != i) := by simp
  simp [supply, List.count_eq_zero_of_not_mem h, fan, erase]

theorem publish (ρ : Values) (i : Wire) (w : W) (xs : List Wire) :
    put (supply ρ (xs.filter (· != i))) i (fan (xs.count i) w) =
      supply (put ρ i w) xs := by
  funext j
  by_cases e : j = i
  · subst j
    simp [put, supply]
  · have h : (j != i) = true := by simp [e]
    simp [put, e, supply, List.count_filter (p := (· != i)) h]

def Net.run (p : Ports) : Net → Option (W × Ports)
  | .output i => take p i
  | .step i g k => do
    let (w, q) ← interact p g
    k.run (put q i (fan (k.demand.count i) w))

/-- Every read succeeds, every leaf is consumed and the result agrees with
direct evaluation, including discarded results and multiple uses in a gate. -/
theorem reduce_correct (k : Net) (ρ : Values) :
    k.run (supply ρ k.demand) = some (k.eval ρ, fun _ => []) := by
  induction k generalizing ρ with
  | output i =>
    have h : supply ρ [] = fun _ => [] := by funext j; rfl
    rw [Net.run, Net.demand, take_supply, h]
    rfl
  | step i g k ih =>
    simp [Net.run, Net.demand, interact_spec, publish, ih, Net.eval]

/-! ## Renaming, inlining and linking -/

def Gate.rename (σ : Wire → Wire) : Gate → Gate
  | .literal v => .literal v
  | .binary op a b => .binary op (σ a) (σ b)
  | .select c y n => .select (σ c) (σ y) (σ n)

theorem Gate.rename_eval (g : Gate) (σ : Wire → Wire) (ρ ρ' : Values)
    (h : ∀ i ∈ g.inputs, ρ' (σ i) = ρ i) :
    (g.rename σ).eval ρ' = g.eval ρ := by
  cases g <;> simp [inputs] at h <;> simp_all [rename, eval]

/-- Aliases between input formals are allowed. New bindings always get fresh ids. -/
def Net.instantiate (σ : Wire → Wire) (fresh : Wire) : Net → Net
  | .output i => .output (σ i)
  | .step i g k =>
    .step fresh (g.rename σ) (k.instantiate (put σ i fresh) (fresh + 1))

theorem instantiate_correct (k : Net) (σ : Wire → Wire) (fresh : Wire) (ρ ρ' : Values)
    (hσ : ∀ i ∈ k.demand, σ i < fresh)
    (hρ : ∀ i ∈ k.demand, ρ' (σ i) = ρ i) :
    (k.instantiate σ fresh).eval ρ' = k.eval ρ := by
  induction k generalizing σ fresh ρ ρ' with
  | output i => exact hρ i (by simp [Net.demand])
  | step i g k ih =>
    have bound (j : Wire) (hj : j ∈ k.demand) (hne : j ≠ i) :
        j ∈ (Net.step i g k).demand := by
      simp [Net.demand, hj, hne]
    have hg := g.rename_eval σ ρ ρ' (fun j hj => hρ j (by simp [Net.demand, hj]))
    rw [Net.instantiate, Net.eval, Net.eval, hg]
    apply ih
    · intro j hj
      by_cases e : j = i
      · simp [put, e]
      · simpa [put, e] using Nat.lt_succ_of_lt (hσ j (bound j hj e))
    · intro j hj
      by_cases e : j = i
      · simp [put, e]
      · have h := bound j hj e
        simp [put, e, Nat.ne_of_lt (hσ j h), hρ j h]

/-- Environment just before returning. -/
def Net.finish (ρ : Values) : Net → Values
  | .output _ => ρ
  | .step i g k => k.finish (put ρ i (g.eval ρ))

def Net.result : Net → Wire
  | .output i => i
  | .step _ _ k => k.result

theorem lookup_result (k : Net) (ρ : Values) : k.finish ρ k.result = k.eval ρ := by
  induction k generalizing ρ with
  | output => rfl
  | step _ _ _ ih => exact ih _

theorem callee_frame (k : Net) (σ : Wire → Wire) (fresh : Wire) (ρ : Values)
    (j : Wire) (hj : j < fresh) :
    (k.instantiate σ fresh).finish ρ j = ρ j := by
  induction k generalizing σ fresh ρ with
  | output => rfl
  | step i g k ih =>
    rw [Net.instantiate, Net.finish, ih _ _ _ (Nat.lt_succ_of_lt hj)]
    simp [put, Nat.ne_of_lt hj]

/-- Replace the output port by a caller continuation receiving its id. -/
def Net.splice (cont : Wire → Net) : Net → Net
  | .output i => cont i
  | .step i g k => .step i g (k.splice cont)

theorem splice_correct (k : Net) (cont : Wire → Net) (ρ : Values) :
    (k.splice cont).eval ρ = (cont k.result).eval (k.finish ρ) := by
  induction k generalizing ρ with
  | output => rfl
  | step _ _ _ ih => exact ih _

/-- A block after renaming runs to the same answer as an isolated invocation
whose formals are read from the caller. Earlier caller bindings stay intact. -/
theorem call_correct (body : Net) (σ : Wire → Wire) (fresh : Wire) (caller : Values)
    (hσ : ∀ i ∈ body.demand, σ i < fresh) :
    let block := body.instantiate σ fresh
    (∀ j < fresh, block.finish caller j = caller j) ∧
    block.finish caller block.result = body.eval (caller ∘ σ) ∧
    block.run (supply caller block.demand) = some (body.eval (caller ∘ σ), fun _ => []) := by
  dsimp only
  have h := instantiate_correct body σ fresh (caller ∘ σ) caller hσ (by intros; rfl)
  exact ⟨callee_frame body σ fresh caller, (lookup_result _ _).trans h, by rw [reduce_correct, h]⟩

/-! ## Replacing a local producer while preserving every downstream use -/

theorem Net.congr_env (k : Net) (ρ ρ' : Values)
    (h : ∀ i ∈ k.demand, ρ i = ρ' i) : k.eval ρ = k.eval ρ' := by
  induction k generalizing ρ ρ' with
  | output i => exact h i (by simp [demand])
  | step i g k ih =>
    have hg : g.eval ρ = g.eval ρ' := by
      have inputs : ∀ j ∈ g.inputs, ρ j = ρ' j := fun j hj => h j (by simp [demand, hj])
      cases g <;> simp [Gate.inputs] at inputs <;> simp_all [Gate.eval]
    rw [eval, eval, hg]
    apply ih
    intro j hj
    by_cases e : j = i
    · simp [put, e]
    · have needed : j ∈ (step i g k).demand := by simp [demand, hj, e]
      simp [put, e, h j needed]

theorem erase_dead (i : Wire) (g : Gate) (k : Net) (ρ : Values)
    (h : i ∉ k.demand) :
    (Net.step i g k).eval ρ = k.eval ρ := by
  apply k.congr_env (put ρ i (g.eval ρ)) ρ
  intro j hj
  have e : j ≠ i := fun eq => h (eq ▸ hj)
  simp [put, e]

theorem replace_gate (i : Wire) (g g' : Gate) (k : Net) (ρ : Values)
    (h : g.eval ρ = g'.eval ρ) :
    (Net.step i g k).eval ρ = (Net.step i g' k).eval ρ := by
  simp only [Net.eval, h]

theorem reuse (i j : Wire) (g : Gate) (k : Net) (ρ : Values)
    (h : ρ j = g.eval ρ) :
    (Net.step i g k).eval ρ = k.eval (put ρ i (ρ j)) := by
  simp only [Net.eval, h]

/-! ## Symbolic specialization over 32-bit words -/

def Op.associative : Op → Bool
  | .add | .mul | .band | .bor | .xor => true
  | _ => false

def Op.commutative : Op → Bool
  | .eq | .ne => true
  | o => o.associative

theorem commute (o : Op) (x y : W) (h : o.commutative) :
    o.exec x y = o.exec y x := by
  cases o <;> simp [Op.commutative, Op.associative] at h
  all_goals simp [Op.exec, BitVec.add_comm, BitVec.mul_comm, BitVec.and_comm,
    BitVec.or_comm, BitVec.xor_comm, eq_comm]

theorem fuse_assoc (o : Op) (x a b : W) (h : o.associative) :
    o.exec (o.exec x a) b = o.exec x (o.exec a b) := by
  cases o <;> simp [Op.associative] at h
  all_goals simp [Op.exec, BitVec.add_assoc, BitVec.mul_assoc, BitVec.and_assoc,
    BitVec.or_assoc, BitVec.xor_assoc]

/-- Fuse two interactions whose combined literal is available on c. A shared
intermediate must be retained until all its remaining consumers are gone. -/
theorem fuse_pair (o : Op) (i j x a b c : Wire) (k : Net) (ρ : Values)
    (h : o.associative) (old : b ≠ i)
    (hc : ρ c = o.exec (ρ a) (ρ b)) (privateUse : i ∉ k.demand) :
    (Net.step i (.binary o x a) (.step j (.binary o i b) k)).eval ρ =
    (Net.step j (.binary o x c) k).eval ρ := by
  simp only [Net.eval, Gate.eval]
  apply k.congr_env
  intro q hq
  have ne : q ≠ i := fun eq => privateUse (eq ▸ hq)
  simp [put, ne, old, hc, fuse_assoc o _ _ _ h]

theorem right_zero (o : Op) (x : W) :
    o.exec x 0 =
      match o with
      | .add | .sub | .bor | .xor => x
      | .mul | .band => 0
      | _ => o.exec x 0 := by
  cases o <;> simp [Op.exec, BitVec.mul_zero]

theorem right_one (x : W) : Op.mul.exec x 1 = x := by simp [Op.exec]

theorem same_input (o : Op) (x : W) :
    o.exec x x =
      match o with
      | .band | .bor => x
      | .sub | .xor | .ne | .lt | .gt => 0
      | .eq | .le | .ge => 1
      | _ => o.exec x x := by
  cases o <;> simp [Op.exec]

theorem same_arm (c x : W) : mux c x x = x := by simp [mux]

theorem constant_binary (o : Op) (a b : Wire) (x y : W) (ρ : Values)
    (ha : ρ a = x) (hb : ρ b = y) :
    (Gate.binary o a b).eval ρ = (Gate.literal (o.exec x y)).eval ρ := by
  simp only [Gate.eval, ha, hb]

theorem constant_guard (c a b : Wire) (ρ : Values) :
    (Gate.select c a b).eval ρ = ρ (if ρ c = 1 then a else b) := by
  simp only [Gate.eval, mux]
  split <;> rfl

#print axioms reduce_correct
#print axioms call_correct
#print axioms fuse_pair

end Sator.Mir
