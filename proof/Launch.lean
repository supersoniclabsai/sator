import GpuImage

/-! A single stream and a caller-preserving policy for queue configuration. -/
namespace Sator.Launch
open GpuImage

def connections (standalone : Bool) (user : Option String) :=
  if standalone then user.or (some "1") else user

theorem preserves_env (own : Bool) (user : String) :
    connections own (some user) = some user := by simp [connections]

theorem library (user : Option String) : connections false user = user := rfl

theorem default_queue : connections true none = some "1" := rfl

theorem idempotent (own : Bool) (user : Option String) :
    connections own (connections own user) = connections own user := by
  cases own <;> cases user <;> rfl

abbrev Run (α β : Type) := Option String → α → β → Option β

theorem independent (run : Run α β)
    (single : ∀ env env' cmd data, run env cmd data = run env' cmd data)
    (input : β) (cmds : List α) (own : Bool) (user : Option String) :
    schedule (cmds.map (run (connections own user))) input =
    schedule (cmds.map (run user)) input := by
  have same : run (connections own user) = run user := by
    funext cmd data
    exact single _ _ _ _
  rw [same]

#print axioms preserves_env
#print axioms library
#print axioms default_queue
#print axioms idempotent
#print axioms independent
end Sator.Launch
