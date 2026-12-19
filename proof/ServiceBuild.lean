import Service

/-!
A compiled service has a closed table of pure, call-free handlers. A
route can refer to a handler only by its position in this table. The
socket, framing and source printer lie outside the pure dispatch model.
-/
namespace Sator.ServiceBuild
open Core Backend

inductive Assignment where
  | literal (v : W)
  | binary (op : Op) (a b : Nat)
  | select (c yes no : Nat)

def lower : Inst → Option Assignment
  | .word v => some (.literal v)
  | .boolean b => some (.literal (bit b))
  | .binary op a b => some (.binary op a b)
  | .select c y n => some (.select c y n)
  | .call .. => none

def expression (ρ : Env) : Assignment → W
  | .literal v => v
  | .binary op a b => op.eval (ρ a) (ρ b)
  | .select c y n => if ρ c = 1 then ρ y else ρ n

def assignments : List (Option Assignment) → Nat → Env → Option Env
  | [], _, ρ => some ρ
  | none :: _, _, _ => none
  | some a :: rest, n, ρ => assignments rest (n+1) (put ρ n (expression ρ a))

def noImports : Signatures := fun _ => none
def pureCalls : Calls := fun _ _ => 0

theorem one {i : Inst} {Γ : Ctx} {t : Ty} (ok : infer noImports Γ i = some t) (ρ : Env) :
    ∃ a, lower i = some a ∧ expression ρ a = run pureCalls ρ i := by
  cases i with
  | call => simp [infer,noImports] at ok
  | _ => exact ⟨_,rfl,rfl⟩

theorem direct (code : List Inst) (ρ : Env) {n : Nat} {Γ Δ : Ctx}
    (ok : check noImports code n Γ = some Δ) :
    assignments (code.map lower) n ρ = some (execute pureCalls code n ρ) := by
  induction code generalizing ρ n Γ with
  | nil => rfl
  | cons inst rest ih =>
    cases step : infer noImports Γ inst with
    | none => simp [check,step] at ok
    | some t =>
      obtain ⟨dest,compiled,eval⟩ := one step ρ
      rw [List.map_cons,compiled,assignments,eval,execute]
      exact ih _ (Γ := put Γ n (some t)) (by simpa [check,step] using ok)

theorem argument_length {ts : List Ty} {args : List W} (m : ArgTypes ts args) :
    args.length = ts.length := by
  induction m with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem bound_arity {params : Params} {fields : Fields} {args : List W}
    (ok : bind params fields = some args) : args.length = params.length := by
  simpa using argument_length (bind_sound ok).1

structure Compiled where
  params : Params
  ret : Ty
  code : List (Option Assignment)
  output : Nat

def compile (h : Handler) : Compiled :=
  ⟨h.params, h.ret, h.body.map lower, h.result⟩

def invoke (f : Compiled) (args : List W) : Option W := do
  if args.length = f.params.length then
    let result ← assignments f.code f.params.length (values args)
    return result f.output
  else none

theorem reject_size (f : Compiled) (args : List W) (bad : args.length ≠ f.params.length) :
    invoke f args = none := by simp [invoke,bad]

theorem handler_agrees (p : Prepared) (args : List W) (scratch : Mir.Values)
    (ok : checked p.handler) (arity : args.length = p.handler.params.length) :
    invoke (compile p.handler) args = some (Scratch.invoke p.plan scratch (values args)) := by
  obtain ⟨Δ,typed,_⟩ := ok
  have compiled := direct p.handler.body (values args) typed
  rw [invocation p scratch args]
  simp only [invoke,compile,arity,ite_true,compiled]
  rfl

/-- Many keys can refer to the same index. The executable contains only
    the compiled metadata and bodies, without the source plans. -/
structure Image where
  keys : List (Route × Nat)
  table : List Compiled

def link (image : Image) (key : Route) : Option Compiled := do
  let slot ← lookup key image.keys
  image.table[slot]?

abbrev Routes := List (Route × Prepared)

structure Corresponds (image : Image) (routes : Routes) : Prop where
  distinct : (routes.map Prod.fst).Nodup
  unique : (image.keys.map Prod.fst).Nodup
  coverage : ∀ key p, (key,p) ∈ routes →
    ∃ slot, (key,slot) ∈ image.keys ∧ image.table[slot]? = some (compile p.handler)
  closed : ∀ key slot, (key,slot) ∈ image.keys → ∃ p, (key,p) ∈ routes

theorem linked {image : Image} {routes : Routes} (same : Corresponds image routes) (key : Route) :
    link image key = (lookup key routes).map (fun p => compile p.handler) := by
  cases source : lookup key routes with
  | some p =>
    obtain ⟨slot,listed,handler⟩ := same.coverage key p (lookup_listed source)
    rw [link,lookup_unique same.unique listed]
    exact handler
  | none =>
    cases target : lookup key image.keys with
    | none => simp [link,target]
    | some slot =>
      obtain ⟨p,entry⟩ := same.closed key slot (lookup_listed target)
      rw [lookup_unique same.distinct entry] at source
      contradiction

theorem reorder {image : Image} {routes : Routes} (same : Corresponds image routes)
    {ordered : List (Route × Nat)} (perm : ordered.Perm image.keys) :
    Corresponds { image with keys := ordered } routes := by
  refine ⟨same.distinct, (perm.map Prod.fst).nodup_iff.mpr same.unique, ?_, ?_⟩
  · intro key p h
    obtain ⟨slot,entry,handler⟩ := same.coverage key p h
    exact ⟨slot,perm.mem_iff.mpr entry,handler⟩
  · exact fun key slot h => same.closed key slot (perm.mem_iff.mp h)

def dispatchImage (image : Image) (key : Route) (fields : Fields) : Option (Ty × W) := do
  let handler ← link image key
  let args ← bind handler.params fields
  let result ← invoke handler args
  return (handler.ret,result)

theorem packaged {image : Image} {routes : Routes} (same : Corresponds image routes)
    (valid : ∀ entry ∈ routes, checked entry.2.handler) (key : Route) (fields : Fields)
    (scratch : Mir.Values) :
    dispatchImage image key fields = preparedDispatch routes key fields scratch := by
  rw [dispatchImage,linked same,preparedDispatch,ite_eq_left same.distinct]
  cases found : lookup key routes with
  | none => rfl
  | some p =>
    have ok : checked p.handler := valid (key,p) (lookup_listed found)
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    cases bound : bind p.handler.params fields with
    | none =>
      change bind p.handler.params fields >>= _ = _
      rw [bound]
      rfl
    | some args =>
      have result := handler_agrees p args scratch ok (bound_arity bound)
      change bind p.handler.params fields >>= _ = _
      rw [bound]
      simp only [Option.bind_eq_bind,Option.bind_some,result]
      rfl

theorem result_type {image : Image} {routes : Routes} (same : Corresponds image routes)
    (valid : ∀ entry ∈ routes, checked entry.2.handler) (key : Route) (fields : Fields)
    {t : Ty} {v : W} (ok : dispatchImage image key fields = some (t,v)) :
    Well t v := by
  rw [packaged same valid key fields (fun _ => 0)] at ok
  exact prepared_sound valid ok

theorem rendering {image : Image} {routes : Routes} (same : Corresponds image routes)
    (valid : ∀ entry ∈ routes, checked entry.2.handler) (key : Route) (fields : Fields)
    {α : Type} (format : Option (Ty × W) → α) :
    format (dispatchImage image key fields) = format (dispatch (erase routes) key fields) := by
  rw [packaged same valid key fields (fun _ => 0),dispatch_equivalent]

#print axioms direct
#print axioms bound_arity
#print axioms reject_size
#print axioms handler_agrees
#print axioms linked
#print axioms reorder
#print axioms packaged
#print axioms result_type
#print axioms rendering
end Sator.ServiceBuild
