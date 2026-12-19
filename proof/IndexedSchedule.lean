import IndexedMemory

/-! Equivalence of the ordered source commands and a plan that combines
    adjacent sweeps. Each pass gets its own order of row completions. -/
namespace Sator.IndexedSchedule
open Sator.IndexedMemory

variable {n k : Nat}

/-- A finite trace, in row indices as used by the chunk scheduler. -/
structure Visits (n : Nat) where
  indices : List Nat
  once : indices.Perm (List.range n)

def Visits.bounded (v : Visits n) : List (Fin n) :=
  v.indices.attach.map (fun j => ⟨j.val, List.mem_range.mp (v.once.mem_iff.mp j.property)⟩)

theorem Visits.values (v : Visits n) : v.bounded.map Fin.val = v.indices := by
  unfold bounded
  rw [List.map_map]
  exact List.attach_map_subtype_val _

theorem no_duplicates {xs : List (Fin n)} (h : (xs.map Fin.val).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => simp
  | cons i tail ih =>
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 (List.mem_map_of_mem hx), ih h.2⟩

theorem Visits.unique (v : Visits n) : v.bounded.Nodup := by
  apply no_duplicates
  rw [v.values]
  exact v.once.symm.nodup List.nodup_range

theorem Visits.covers (v : Visits n) (i : Fin n) : i ∈ v.bounded := by
  have hx : i.val ∈ v.bounded.map Fin.val := by
    rw [v.values, v.once.mem_iff]
    exact List.mem_range.mpr i.isLt
  obtain ⟨j, mem, eq⟩ := List.mem_map.mp hx
  exact Fin.ext eq ▸ mem

theorem Visits.full_sweep (v : Visits n) (body : Fin n → Row k → Row k) (m : Flat n k) :
    rows (sweep body m v.bounded) = fun i => body i (rows m i) := by
  funext i
  exact (sweep_at body m v.bounded v.unique i).trans (ite_eq_left (v.covers i))

abbrev Body (n k : Nat) := Fin n → Row k → Row k

/-- The row functions can read prior writes in the same row. -/
def together (fs : List (Body n k)) (i : Fin n) (r : Row k) :=
  fs.foldl (fun a f => f i a) r

theorem row_equation (fs : List (Body n k)) (a : Store n k) (i : Fin n) :
    model (fs.map Cmd.each) a i = together fs i (a i) := by
  induction fs generalizing a with
  | nil => rfl
  | cons f fs ih => exact ih (spec a (.each f))

inductive Stage (n k : Nat) where
  | point (i : Fin n) (c : Fin k) (value : Store n k → Nat)
  | group (first : Body n k) (rest : List (Body n k))

def original : Stage n k → List (Cmd n k)
  | .point i c v => [.point i c v]
  | .group f fs => (f :: fs).map Cmd.each

def expand (plan : List (Stage n k)) := plan.flatMap original

def perform (order : Visits n) (m : Flat n k) : Stage n k → Flat n k
  | .point i c v => put m i c (v (rows m))
  | .group f fs => sweep (together (f :: fs)) m order.bounded

theorem stage_ok (v : Visits n) (m : Flat n k) (s : Stage n k) :
    rows (perform v m s) = model (original s) (rows m) := by
  cases s with
  | point => exact put_ok _ _ _ _
  | group f fs =>
    rw [perform, v.full_sweep, original]
    funext i
    exact (row_equation _ _ _).symm

/-- Every point store observes the completed store of the preceding pass.
    Each group starts from that store with a fresh completion order. -/
def scheduled (visits : Nat → Visits n) (m : Flat n k) : List (Stage n k) → Flat n k
  | [] => m
  | s :: tail => scheduled (fun j => visits (j+1)) (perform (visits 0) m s) tail

theorem scheduled_model (vs : Nat → Visits n) (m : Flat n k) (plan : List (Stage n k)) :
    rows (scheduled vs m plan) = model (expand plan) (rows m) := by
  induction plan generalizing vs m with
  | nil => rfl
  | cons s plan ih =>
    rw [scheduled, ih, stage_ok]
    simp only [expand, List.flatMap_cons, model, List.foldl_append]

theorem refines_source (vs : Nat → Visits n) (m : Flat n k)
    {plan : List (Stage n k)} {cmds : List (Cmd n k)} (same : expand plan = cmds) :
    rows (scheduled vs m plan) = rows (run cmds m) := by
  rw [scheduled_model, refines, same]

theorem preserves {allow : Fin n → Fin k → Prop} {post : Store n k → Store n k → Prop}
    (vs : Nat → Visits n) (m : Flat n k)
    {plan : List (Stage n k)} {cmds : List (Cmd n k)} (same : expand plan = cmds)
    (checked : Keeps allow (rows m) (rows (run cmds m)) ∧ post (rows m) (rows (run cmds m))) :
    Keeps allow (rows m) (rows (scheduled vs m plan)) ∧
      post (rows m) (rows (scheduled vs m plan)) := by
  rw [refines_source vs m same]
  exact checked

#print axioms Visits.full_sweep
#print axioms row_equation
#print axioms stage_ok
#print axioms refines_source
#print axioms preserves
end Sator.IndexedSchedule
