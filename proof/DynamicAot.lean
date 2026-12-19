import Dynamic

/-!
Direct, ordered template installers for the standalone recursive runtime.
An operation either succeeds with the updated graph and wire vector, or
fails with a reason. The caller discards a failed invocation.
-/
namespace Sator.Dynamic.Aot

abbrev Installer (ε σ : Type) := σ → Except ε σ

structure Header where
  params : List Kind
  result : Nat
  out : Kind
  nodes : Nat

structure Template (α : Type) where
  header : Header
  body : List α

structure Native (ε σ : Type) where
  header : Header
  code : Installer ε σ

variable {α ε σ : Type}

def thenDo (f g : Installer ε σ) : Installer ε σ :=
  fun s => match f s with
    | .error e => .error e
    | .ok t => g t

def ordinary (perform : α → Installer ε σ) : List α → Installer ε σ
  | [] => Except.ok
  | a :: rest => fun s => do
    let next ← perform a s
    ordinary perform rest next

def direct (perform : α → Installer ε σ) (actions : List α) : Installer ε σ :=
  actions.foldr (fun a after => thenDo (perform a) after) Except.ok

theorem direct_exact (perform : α → Installer ε σ) (actions : List α) :
    direct perform actions = ordinary perform actions := by
  induction actions with
  | nil => rfl
  | cons a rest ih =>
    change thenDo (perform a) (direct perform rest) = _
    rw [ih]
    funext s
    simp only [thenDo, ordinary]
    cases perform a s <;> rfl

theorem split_exact (perform : α → Installer ε σ) (before after : List α) :
    direct perform (before ++ after) =
    thenDo (direct perform before) (direct perform after) := by
  induction before with
  | nil => rfl
  | cons a rest ih =>
    change thenDo (perform a) (direct perform (rest ++ after)) =
      thenDo (thenDo (perform a) (direct perform rest)) _
    rw [ih]
    funext s
    simp only [thenDo]
    cases perform a s <;> rfl

def chunks (perform : α → Installer ε σ) : List (List α) → Installer ε σ
  | [] => Except.ok
  | chunk :: rest => thenDo (direct perform chunk) (chunks perform rest)

theorem chunks_exact (perform : α → Installer ε σ) (groups : List (List α)) :
    chunks perform groups = ordinary perform groups.flatten := by
  rw [← direct_exact]
  induction groups with
  | nil => rfl
  | cons part rest ih => simp only [chunks, ih, List.flatten_cons, split_exact]

def specialize (perform : α → Installer ε σ) (t : Template α) : Native ε σ :=
  ⟨t.header, direct perform t.body⟩

def interpret (perform : α → Installer ε σ) (t : Template α) : Native ε σ :=
  ⟨t.header, ordinary perform t.body⟩

theorem same_specialization (perform : α → Installer ε σ) (t : Template α) :
    specialize perform t = interpret perform t := by
  simp [specialize, interpret, direct_exact]

/-- The generated dispatch table is indexed in the original declaration order. -/
theorem lookup (perform : α → Installer ε σ) (book : List (Template α)) (id : Nat) :
    (book.map (specialize perform))[id]? = book[id]?.map (interpret perform) := by
  have same : specialize perform = interpret perform := funext (same_specialization perform)
  rw [same, List.getElem?_map]

/-- The initial operation admits the expansion and installs the arguments.
    The final operation connects the result to the waiting consumer. -/
def install (start finish : Header → Installer ε σ) (missing : ε)
    (entry : Option (Native ε σ)) : Installer ε σ :=
  match entry with
  | none => fun _ => .error missing
  | some t => thenDo (start t.header) (thenDo t.code (finish t.header))

theorem same_install (perform : α → Installer ε σ) (book : List (Template α))
    (start finish : Header → Installer ε σ) (missing : ε) :
    (fun id : Nat => install start finish missing (book.map (specialize perform))[id]?) =
    (fun id : Nat => install start finish missing (book[id]?.map (interpret perform))) := by
  funext id
  rw [lookup]

/-- Any common scheduler receives extensionally identical expansion
    functions, including on errors, resource checks and recursive calls. -/
theorem same_run (perform : α → Installer ε σ) (book : List (Template α))
    (start finish : Header → Installer ε σ) (missing : ε)
    (scheduler : (Nat → Installer ε σ) → σ → Option σ)
    (complete : σ → Bool) (fuel : Nat) (s : σ) :
    drive complete
      (scheduler (fun id => install start finish missing (book.map (specialize perform))[id]?))
      fuel s =
    drive complete
      (scheduler (fun id => install start finish missing (book[id]?.map (interpret perform))))
      fuel s := by
  rw [same_install]

#print axioms direct_exact
#print axioms chunks_exact
#print axioms lookup
#print axioms same_install
#print axioms same_run
end Sator.Dynamic.Aot
