import Backend
import MirCore
import Scratch

/-! Reusable scheduler at the pure HTTP dispatch boundary. -/
namespace Sator.Backend

open Sator.Core

structure Prepared where
  handler : Handler
  plan : Scratch.Plan
  scheduled : Mir.schedule handler.result handler.body handler.params.length = some plan.net
  words : Nat
  fits : words ≤ handler.body.length + handler.params.length

def erase (routes : List (Route × Prepared)) : List (Route × Handler) :=
  routes.map fun (key, p) => (key, p.handler)

theorem erase_lookup (key : Route) (routes : List (Route × Prepared)) :
    lookup key (erase routes) = (lookup key routes).map Prepared.handler := by
  induction routes with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k, p⟩ := kv
    by_cases e : key = k <;> simp [lookup, erase, e] at ih ⊢
    exact ih

theorem invocation (p : Prepared) (scratch : Mir.Values) (args : List W) :
    Scratch.invoke p.plan scratch (values args) =
    execute (fun _ _ => 0) p.handler.body p.handler.params.length (values args) p.handler.result := by
  rw [Scratch.invoke_eq]
  exact Mir.schedule_correct _ _ _ _ _ p.scheduled

def preparedDispatch (routes : List (Route × Prepared)) (key : Route) (fields : Fields)
    (scratch : Mir.Values) : Option (Ty × W) := do
  if (routes.map Prod.fst).Nodup then
    let p ← lookup key routes
    let args ← bind p.handler.params fields
    return (p.handler.ret, Scratch.invoke p.plan scratch (values args))
  else none

theorem dispatch_equivalent (routes : List (Route × Prepared)) (key : Route) (fields : Fields)
    (scratch : Mir.Values) :
    preparedDispatch routes key fields scratch = dispatch (erase routes) key fields := by
  have keys : (erase routes).map Prod.fst = routes.map Prod.fst := by
    simp [erase, Function.comp_def]
  unfold preparedDispatch dispatch
  rw [keys, erase_lookup]
  cases h : lookup key routes <;> simp [invocation]

theorem prior_frame_irrelevant (routes : List (Route × Prepared)) (key : Route)
    (fields : Fields) (before after : Mir.Values) :
    preparedDispatch routes key fields before = preparedDispatch routes key fields after := by
  rw [dispatch_equivalent, dispatch_equivalent]

theorem prepared_sound {routes : List (Route × Prepared)} {key : Route} {fields : Fields}
    {scratch : Mir.Values} {t : Ty} {v : W}
    (valid : ∀ pair ∈ routes, checked pair.2.handler)
    (ok : preparedDispatch routes key fields scratch = some (t, v)) : Well t v := by
  rw [dispatch_equivalent] at ok
  refine (dispatch_sound (fun pair member => ?_) ok).1
  obtain ⟨entry, listed, rfl⟩ := List.mem_map.mp member
  exact valid entry listed

def required : List (Route × Prepared) → Nat
  | [] => 0
  | (_, p) :: rest => max p.words (required rest)

theorem worker_capacity {routes : List (Route × Prepared)} {key : Route} {plan : Prepared}
    (limits : ∀ pair ∈ routes, pair.2.handler.body.length + pair.2.handler.params.length ≤ 65536)
    (found : lookup key routes = some plan) :
    plan.words ≤ required routes ∧ required routes ≤ 65536 := by
  have all : (∀ pair ∈ routes, pair.2.words ≤ required routes) ∧ required routes ≤ 65536 := by
    clear found
    induction routes with
    | nil => simp [required]
    | cons pair rest ih =>
      obtain ⟨k, p⟩ := pair
      have bound : p.words ≤ 65536 := Nat.le_trans p.fits (limits (k,p) (by simp))
      obtain ⟨small, big⟩ := ih (fun q h => limits q (List.mem_cons_of_mem _ h))
      simp only [required]
      refine ⟨?_, by omega⟩
      intro pair h
      rcases List.mem_cons.mp h with rfl | m
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (small _ m) (Nat.le_max_right _ _)
  exact ⟨all.1 _ (lookup_listed found), all.2⟩

#print axioms dispatch_equivalent
#print axioms prior_frame_irrelevant
#print axioms prepared_sound
#print axioms worker_capacity

end Sator.Backend
