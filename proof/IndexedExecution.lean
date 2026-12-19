import IndexedBytes
import IndexedSchedule
import IndexedDispatch

/-! Connect the concrete partition, fused command sequence and the
    mutable output projection. Each group may have a different cost,
    worker count and completion order. -/
namespace Sator.IndexedExecution
open IndexedSchedule IndexedMemory IndexedBytes

variable {n k : Nat}

structure Completion (n : Nat) where
  workers : Nat
  work : Nat
  blocks : List (List Nat)
  live : 0 < workers
  order : blocks.Perm (IndexedDispatch.chunks workers n work)

def Completion.visits (c : Completion n) : Visits n :=
  ⟨c.blocks.flatten, IndexedDispatch.completion c.live c.order⟩

def execute (done : Nat → Completion n) (plan : List (Stage n k)) (m : Flat n k) :=
  scheduled (fun j => (done j).visits) m plan

theorem agreement (done : Nat → Completion n)
    {plan : List (Stage n k)} {cmds : List (Cmd n k)} (same : expand plan = cmds)
    (m : Flat n k) : rows (execute done plan m) = model cmds (rows m) := by
  rw [execute, scheduled_model, same]

/-- The input words must be valid, the procedure and its arguments fixed.
    Even initial scratch contents can differ between implementations. -/
theorem identical_bytes {s : Schema k} {data : List Byte} {xs : List Nat}
    (ok : IndexedBytes.read s data = some (n, xs))
    (done : Nat → Completion n)
    {plan : List (Stage n k)} {cmds : List (Cmd n k)} (same : expand plan = cmds)
    (a b : Flat n k) :
    response s (rows (execute done plan (install (payload s n) xs a))) =
      response s (rows (run cmds (install (payload s n) xs b))) :=
  same_response ok cmds (execute done plan) (agreement done same) a b

theorem with_contract {allow : Fin n → Fin k → Prop} {post : Store n k → Store n k → Prop}
    {s : Schema k} {data : List Byte} {xs : List Nat}
    (ok : IndexedBytes.read s data = some (n, xs))
    (done : Nat → Completion n)
    {plan : List (Stage n k)} {cmds : List (Cmd n k)} (same : expand plan = cmds)
    (a b : Flat n k)
    (checked : ∀ m, Keeps allow (rows m) (rows (run cmds m)) ∧
      post (rows m) (rows (run cmds m))) :
    let initial := install (payload s n) xs a
    let final := rows (execute done plan initial)
    Keeps allow (rows initial) final ∧ post (rows initial) final ∧
      response s final = response s (rows (run cmds (install (payload s n) xs b))) ∧
      data.length ≤ 8388980 ∧ (response s final).length ≤ 8388608 := by
  let m := install (payload s n) xs a
  have law := preserves (fun j => (done j).visits) m same (checked m)
  exact ⟨law.1, law.2, identical_bytes ok done same a b, accepted_size ok _⟩

#print axioms agreement
#print axioms identical_bytes
#print axioms with_contract
end Sator.IndexedExecution
