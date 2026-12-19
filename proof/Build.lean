import Std

/-! Root-scoped build declarations. File identity and digests are supplied
    by the trusted filesystem layer. Validation precedes publication. -/
namespace Sator.Build

inductive Product where
  | binary | object | library | wasm | verilog | ptx | cubin | sass | cuda | assembly | x86
  | c | header | rust | proof | antt | certificate
  deriving DecidableEq

inductive Kind where | ordinary | tensor | physics
  deriving DecidableEq

def products (kind : Kind) : List Product → List Product
  | [] => [match kind with
    | .ordinary | .tensor => .binary
    | .physics => .proof]
  | x :: xs => x :: xs

theorem nonempty (k : Kind) (xs : List Product) : products k xs ≠ [] := by
  cases xs <;> simp [products]

theorem selected {k : Kind} {xs : List Product} (h : xs ≠ []) :
    products k xs = xs := by cases xs <;> simp_all [products]

def withOutput (k : Kind) (shared : Bool) (requested : List Product) : List Product :=
  if k = .tensor ∧ shared ∧ requested = [] then [.library] else products k requested

theorem tensor_default :
    withOutput .tensor false [] = [.binary] ∧ withOutput .tensor true [] = [.library] := by
  decide

theorem explicit_priority (k : Kind) (shared : Bool) (xs : List Product) (h : xs ≠ []) :
    withOutput k shared xs = xs := by simp [withOutput, h, selected h]

structure Request where
  entry : Option String
  verify : Bool
  contracts : List String

def merge (root cli : Request) : Request :=
  ⟨cli.entry.or root.entry,root.verify || cli.verify, root.contracts ++ cli.contracts⟩

theorem preserves_verification (root cli : Request)
    (h : root.verify ∨ cli.verify) : (merge root cli).verify := by
  simpa [merge] using h

theorem preserves_contracts (root cli : Request) (path : String) :
    path ∈ (merge root cli).contracts ↔ path ∈ root.contracts ∨ path ∈ cli.contracts := by
  simp [merge]

def choose (active seen : List Nat) (id : Nat) : Option (List Nat) :=
  if id ∈ active then none else if id ∈ seen then some seen else some (id::seen)

theorem cycle (active seen : List Nat) (id : Nat) (h : id ∈ active) :
    choose active seen id = none := by simp [choose,h]

theorem once {active seen next : List Nat} {id : Nat}
    (fresh : seen.Nodup) (h : choose active seen id = some next) :
    next.Nodup ∧ id ∈ next ∧ ∀ j ∈ seen, j ∈ next := by
  unfold choose at h
  split at h
  · contradiction
  split at h <;> simp only [Option.some.injEq] at h <;> subst next <;> simp_all

def stage (emit : Product → Option α) : List Product → Option (List α)
  | [] => some []
  | p::ps => do
    let x ← emit p
    let rest ← stage emit ps
    pure (x::rest)

theorem all_checked (emit : Product → Option α) (ps : List Product) (data : List α)
    (h : stage emit ps = some data) :
    ps.map emit = data.map some := by
  induction ps generalizing data with
  | nil =>
    simp [stage] at h
    subst data
    rfl
  | cons p ps ih =>
    cases hp : emit p <;> cases hr : stage emit ps <;> simp [stage,hp,hr] at h
    subst data
    simp [hp,ih _ hr]

theorem failure (emit : Product → Option α) (ps : List Product) (p : Product)
    (required : p ∈ ps) (bad : emit p = none) : stage emit ps = none := by
  induction ps with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp required with rfl | tail
    · simp [stage,bad]
    · simp [stage,ih tail]

abbrev Data := List Nat
abbrev Dir := String → Option Data

def publish (old : Dir) (staged : Option Dir) : Dir :=
  match staged with
    | none => old
    | some next => fun k => (next k).or (old k)

theorem fail_closed (old : Dir) : publish old none = old := rfl
theorem untouched (old next : Dir) (k : String) (h : next k = none) :
    publish old (some next) k = old k := by simp [publish,h]
theorem complete (old next : Dir) (k : String) (bs : Data) (h : next k = some bs) :
    publish old (some next) k = some bs := by simp [publish,h]

#print axioms nonempty
#print axioms tensor_default
#print axioms explicit_priority
#print axioms preserves_verification
#print axioms preserves_contracts
#print axioms cycle
#print axioms once
#print axioms all_checked
#print axioms failure
#print axioms fail_closed
#print axioms complete
end Sator.Build
