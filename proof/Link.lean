import Core

/-!
Symbolic scalar assembly. The local checker sees only the signatures declared
by its own module. Linking rewrites function indices and preserves value IDs.
-/
namespace Sator.Link
open Core

abbrev Sig := List Ty × Ty

inductive Key where
  | external (name : String)
  | internal (owner : Nat) (name : String)
  deriving DecidableEq

inductive Decl where
  | exported (name : String) (sig : Sig)
  | imported (name : String) (sig : Sig)
  | hidden (name : String) (sig : Sig)
  | law
  | unknown

def request (owner : Nat) : Decl → Option (Key × Sig)
  | .exported name s | .imported name s => some (.external name, s)
  | .hidden name s => some (.internal owner name, s)
  | .law | .unknown => none

abbrev Table := Key → Option (Sig × Nat)
abbrev Scope := Nat → Decl

def localTypes (owner : Nat) (d : Scope) : Signatures :=
  fun i => (request owner (d i)).map Prod.snd

/-- No fallback to the global table for missing local names or laws. -/
def lookup (t : Table) (key : Key) (s : Sig) : Option Nat :=
  match t key with
  | some (actual, id) => if s = actual then some id else none
  | none => none

def resolve (t : Table) (owner : Nat) (d : Decl) : Option Nat := do
  let (k, s) ← request owner d
  lookup t k s

theorem exact_signature (t : Table) (key : Key) (s : Sig) (id : Nat) :
    lookup t key s = some id ↔ t key = some (s, id) := by
  unfold lookup
  cases h : t key with
  | none => simp
  | some entry =>
    obtain ⟨actual, j⟩ := entry
    by_cases eq : s = actual
    · simp [eq]
    · simp [eq, Ne.symm eq]

theorem explicit_import (t : Table) (owner : Nat) (name : String) (s : Sig) (id : Nat) :
    resolve t owner (.imported name s) = some id ↔
      t (.external name) = some (s, id) := exact_signature t _ _ _

theorem private_only (t : Table) (owner : Nat) (name : String) (s : Sig) (id : Nat) :
    resolve t owner (.hidden name s) = some id ↔
      t (.internal owner name) = some (s, id) := exact_signature t _ _ _

theorem no_capture (name other : String) {a b : Nat} (h : a ≠ b) :
    Key.internal a name ≠ Key.internal b other ∧
    Key.internal a name ≠ Key.external other := by simp [h]

theorem no_implicit_calls (t : Table) (owner : Nat) :
    resolve t owner .law = none ∧ resolve t owner .unknown = none := ⟨rfl, rfl⟩

/-- A declaration must occupy a free spelling in the local symbol table. -/
def declare (m : String → Option Nat) (s : String) (i : Nat) :
    Option (String → Option Nat) :=
  match m s with
  | some _ => none
  | none => some (fun x => if x = s then some i else m x)

theorem duplicate_fails (m : String → Option Nat) (s : String) (i j : Nat)
    (h : m s = some i) : declare m s j = none := by simp [declare, h]

theorem fresh_binding (m m' : String → Option Nat) (s : String) (i : Nat)
    (h : declare m s i = some m') :
    m s = none ∧ m' s = some i ∧ ∀ x, x ≠ s → m' x = m x := by
  cases old : m s with
  | some id => simp [declare, old] at h
  | none =>
    simp [declare, old] at h
    subst m'
    simp
    intro _ e eq
    contradiction

def Disjoint (a b : Table) : Prop := ∀ k, a k = none ∨ b k = none

def union (a b : Table) : Table :=
  fun k => match a k with
  | none => b k
  | some v => some v

theorem association (a b c : Table) : union (union a b) c = union a (union b c) := by
  funext k
  cases h : a k <;> simp [union, h]

theorem reorder (a b : Table) (ok : Disjoint a b) : union a b = union b a := by
  funext k
  rcases ok k with h | h
  · cases hb : b k <;> simp [union, h, hb]
  · cases ha : a k <;> simp [union, h, ha]

theorem duplicate_providers (a b : Table) (k : Key) (x y : Sig × Nat)
    (ha : a k = some x) (hb : b k = some y) : ¬Disjoint a b := by
  intro d
  have := d k
  simp [ha, hb] at this

/-! ## Typed relocation -/

def relocate (σ : Nat → Nat) : Inst → Inst
  | .call f args => .call (σ f) args
  | i => i

def Resolved (owner : Nat) (m : Scope) (table : Table) (σ : Nat → Nat) : Prop :=
  ∀ i s, localTypes owner m i = some s → resolve table owner (m i) = some (σ i)

def Provides (table : Table) (globalTypes : Signatures) : Prop :=
  ∀ key sig id, table key = some (sig, id) → globalTypes id = some sig

theorem relocate_type (owner : Nat) (m : Scope) (table : Table) (σ : Nat → Nat)
    (T : Signatures) (done : Resolved owner m table σ) (exports : Provides table T)
    (i : Nat) (s : Sig) (ok : localTypes owner m i = some s) : T (σ i) = some s := by
  have found := done i s ok
  cases h : request owner (m i) with
  | none => simp [localTypes, h] at ok
  | some p =>
    obtain ⟨k, sig⟩ := p
    simp [localTypes, h] at ok
    subst sig
    simp [resolve, h] at found
    exact exports k s (σ i) ((exact_signature _ _ _ _).mp found)

def Agrees (S T : Signatures) (σ : Nat → Nat) : Prop :=
  ∀ i s, S i = some s → T (σ i) = some s

theorem relocate_infer {S T : Signatures} {σ : Nat → Nat} (agree : Agrees S T σ)
    (Γ : Ctx) (i : Inst) (t : Ty) (h : infer S Γ i = some t) :
    infer T Γ (relocate σ i) = some t := by
  cases i with
  | call f xs =>
    cases hf : S f with
    | none => simp [infer, hf] at h
    | some s => simpa [infer, relocate, agree f s hf, hf] using h
  | _ => exact h

theorem relocate_check {S T : Signatures} {σ : Nat → Nat} (agree : Agrees S T σ)
    (xs : List Inst) (n : Nat) (Γ Δ : Ctx) (ok : check S xs n Γ = some Δ) :
    check T (xs.map (relocate σ)) n Γ = some Δ := by
  induction xs generalizing n Γ with
  | nil => exact ok
  | cons i rest ih =>
    cases h : infer S Γ i with
    | none => simp [check, h] at ok
    | some t =>
      have h' := relocate_infer agree Γ i t h
      simp [check, h] at ok
      simp [check, h', ih (n + 1) _ ok]

def pull (σ : Nat → Nat) (G : Calls) : Calls := fun i => G (σ i)

theorem relocate_inst (σ : Nat → Nat) (G : Calls) (ρ : Env) (i : Inst) :
    run G ρ (relocate σ i) = run (pull σ G) ρ i := by cases i <;> rfl

theorem relocate_execution (σ : Nat → Nat) (G : Calls) (xs : List Inst) (n : Nat) (ρ : Env) :
    execute G (xs.map (relocate σ)) n ρ = execute (pull σ G) xs n ρ := by
  induction xs generalizing n ρ with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, execute, relocate_inst, ih]

/-- Global index allocation may change if files are reordered. Accessing
the same providers through either set of indices gives identical results. -/
theorem renumber (σ τ : Nat → Nat) (G H : Calls) (xs : List Inst) (n : Nat) (ρ : Env)
    (agree : ∀ i args, G (σ i) args = H (τ i) args) :
    execute G (xs.map (relocate σ)) n ρ = execute H (xs.map (relocate τ)) n ρ := by
  have h : pull σ G = pull τ H := funext fun i => funext (agree i)
  rw [relocate_execution, relocate_execution, h]

theorem linked (owner : Nat) (m : Scope) (table : Table) (σ : Nat → Nat) (T : Signatures)
    (done : Resolved owner m table σ) (exports : Provides table T)
    (G : Calls) (sf : Realizes T G) (xs : List Inst) (n : Nat) (Γ Δ : Ctx) (ρ : Env)
    (typed : Models Γ ρ) (ok : check (localTypes owner m) xs n Γ = some Δ) :
    let code := xs.map (relocate σ)
    check T code n Γ = some Δ ∧
    execute G code n ρ = execute (pull σ G) xs n ρ ∧
    Models Δ (execute G code n ρ) := by
  have ag : Agrees (localTypes owner m) T σ :=
    relocate_type owner m table σ T done exports
  have h := relocate_check ag xs n Γ Δ ok
  exact ⟨h, relocate_execution _ _ _ _ _, check_sound sf _ typed h⟩

#print axioms linked
#print axioms reorder
#print axioms renumber
/-! ## Canonical instruction records after lexing punctuation -/

def spelling : Op → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .band => "and"
  | .bor => "or"
  | .bxor => "xor"
  | .eq => "eq"
  | .ne => "ne"
  | .lt => "lt"
  | .le => "le"
  | .gt => "gt"
  | .ge => "ge"

def opcode : String → Option Op
  | "add" => some .add
  | "sub" => some .sub
  | "mul" => some .mul
  | "and" => some .band
  | "or" => some .bor
  | "xor" => some .bxor
  | "eq" => some .eq
  | "ne" => some .ne
  | "lt" => some .lt
  | "le" => some .le
  | "gt" => some .gt
  | "ge" => some .ge
  | _ => none

theorem opcode_roundtrip (o : Op) : opcode (spelling o) = some o := by
  cases o <;> rfl

inductive Record where
  | word (s : String)
  | bit (b : Bool)
  | binary (op x y : String)
  | select (c y n : String)
  | call (name : String) (actuals : List String)

def encode (names : Nat → String) : Inst → Record
  | .word w => .word w.toNat.repr
  | .boolean b => .bit b
  | .binary op x y => .binary (spelling op) x.repr y.repr
  | .select c y n => .select c.repr y.repr n.repr
  | .call f args => .call (names f) (args.map Nat.repr)

def numbers : List String → Option (List Nat)
  | [] => some []
  | s :: ss => do return (← s.toNat?) :: (← numbers ss)

theorem numbers_roundtrip (xs : List Nat) :
    numbers (xs.map Nat.repr) = some xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [numbers, ih]

def decode (ids : String → Option Nat) : Record → Option Inst
  | .word s => do
    let n ← s.toNat?
    if h : n < 2 ^ 32 then return .word (BitVec.ofNatLT n h) else none
  | .bit b => some (.boolean b)
  | .binary op x y => do return .binary (← opcode op) (← x.toNat?) (← y.toNat?)
  | .select c y n => do return .select (← c.toNat?) (← y.toNat?) (← n.toNat?)
  | .call name args => do return .call (← ids name) (← numbers args)

theorem record_roundtrip (names : Nat → String) (ids : String → Option Nat) (i : Inst)
    (visible : ∀ f args, i = .call f args → ids (names f) = some f) :
    decode ids (encode names i) = some i := by
  cases i with
  | word w => simp [encode, decode, w.isLt]
  | boolean => rfl
  | binary => simp [encode, decode, opcode_roundtrip]
  | select => simp [encode, decode]
  | call f args => simp [encode, decode, visible f args rfl, numbers_roundtrip]

def emit (names : Nat → String) : Nat → List Inst → List (String × Record)
  | _, [] => []
  | n, i :: xs => (n.repr, encode names i) :: emit names (n+1) xs

def read (ids : String → Option Nat) : Nat → List (String × Record) → Option (List Inst)
  | _, [] => some []
  | n, (dst, record) :: xs =>
    if dst.toNat? = some n then do
      return (← decode ids record) :: (← read ids (n+1) xs)
    else none

theorem body_roundtrip (names : Nat → String) (ids : String → Option Nat)
    (n : Nat) (xs : List Inst)
    (visible : ∀ f args, Inst.call f args ∈ xs → ids (names f) = some f) :
    read ids n (emit names n xs) = some xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons i xs ih =>
    have hi := record_roundtrip names ids i (fun f args h => visible f args (by simp [h]))
    have ht := ih (n + 1) (fun f args h => visible f args (by simp [h]))
    simp [emit, read, hi, ht]

#print axioms body_roundtrip

end Sator.Link
