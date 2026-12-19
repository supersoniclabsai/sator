import Core
import Mir

/-! Relate the shared, numbered scalar contract to the linear MIR schedule. -/

namespace Sator.Mir

def opcode : Core.Op → Op
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .band => .band
  | .bor => .bor
  | .bxor => .xor
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le
  | .gt => .gt
  | .ge => .ge

theorem opcode_correct (op : Core.Op) (x y : W) :
    (opcode op).exec x y = op.eval x y := by
  cases op <;> simp [opcode, Op.exec, Core.Op.eval, Core.bit]

def gate : Core.Inst → Option Gate
  | .word x => some (.literal x)
  | .boolean b => some (.literal (Core.bit b))
  | .binary op a b => some (.binary (opcode op) a b)
  | .select c a b => some (.select c a b)
  | .call _ _ => none

theorem gate_correct {i : Core.Inst} {g : Gate} (h : gate i = some g)
    (F : Core.Calls) (ρ : Values) : g.eval ρ = Core.run F ρ i := by
  cases i <;> simp [gate] at h <;> subst g <;>
    simp [Gate.eval, opcode_correct, Core.run, mux]

def schedule (result : Wire) : List Core.Inst → Nat → Option Net
  | [], _ => some (.output result)
  | i :: rest, n => do
    let g ← gate i
    let k ← schedule result rest (n + 1)
    return .step n g k

theorem schedule_correct (xs : List Core.Inst) (result n : Wire) (ρ : Values)
    (F : Core.Calls) {k : Net} (h : schedule result xs n = some k) :
    k.eval ρ = Core.execute F xs n ρ result := by
  induction xs generalizing n ρ k with
  | nil => simp [schedule] at h; subst k; rfl
  | cons i xs ih =>
    cases hg : gate i with
    | none => simp [schedule, hg] at h
    | some g =>
      cases hk : schedule result xs (n+1) with
      | none => simp [schedule, hg, hk] at h
      | some rest =>
        simp [schedule, hg, hk] at h
        subst k
        rw [Net.eval, gate_correct hg F ρ, Core.execute]
        exact ih _ _ hk

/-- Every instruction accepted by the checker after call expansion is schedulable. -/
theorem schedule_complete (xs : List Core.Inst) (result n : Wire) {Γ Δ : Core.Ctx}
    (h : Core.check (fun _ => none) xs n Γ = some Δ) :
    ∃ k, schedule result xs n = some k := by
  induction xs generalizing n Γ with
  | nil => exact ⟨.output result, rfl⟩
  | cons i xs ih =>
    cases hi : Core.infer (fun _ => none) Γ i with
    | none => simp [Core.check, hi] at h
    | some t =>
      have hasGate : ∃ g, gate i = some g := by
        cases i <;> simp [gate] <;> simp [Core.infer] at hi
      obtain ⟨g, hg⟩ := hasGate
      obtain ⟨k, hk⟩ := ih (n + 1) (Γ := Core.put Γ n (some t)) (by
        simpa [Core.check, hi] using h)
      exact ⟨.step n g k, by simp [schedule, hg, hk]⟩

theorem checked_reduction (xs : List Core.Inst) (result n : Wire) (ρ : Values)
    (F : Core.Calls) {Γ Δ : Core.Ctx} {t : Core.Ty}
    (typed : Core.Models Γ ρ)
    (h : Core.check (fun _ => none) xs n Γ = some Δ) (ret : Δ result = some t) :
    ∃ k, schedule result xs n = some k ∧
      k.run (supply ρ k.demand) = some (Core.execute F xs n ρ result, fun _ => []) ∧
      Core.Well t (Core.execute F xs n ρ result) := by
  have realized : Core.Realizes (fun _ => none) F := by
    intro _ _ _ _ impossible
    contradiction
  obtain ⟨k, hk⟩ := schedule_complete xs result n h
  exact ⟨k, hk, by rw [reduce_correct, schedule_correct xs result n ρ F hk],
    Core.valid_output realized xs typed h ret⟩

/-- The callee must implement its specified function on its actual argument
tuple. The theorem then justifies substituting caller wire ids at a call site. -/
theorem inline_call (F : Core.Calls) (f : Nat) (args : List Wire) (body : Net)
    (caller : Values) (fresh : Wire)
    (live : ∀ a ∈ args, a < fresh)
    (closed : ∀ i ∈ body.demand, i < args.length)
    (implements : body.eval (fun i => ((args.map caller)[i]?).getD 0) = F f (args.map caller)) :
    let block := body.instantiate (fun i => args[i]?.getD 0) fresh
    (∀ j < fresh, block.finish caller j = caller j) ∧
    block.run (supply caller block.demand) =
      some (Core.run F caller (.call f args), fun _ => []) := by
  let σ := fun i : Wire => args[i]?.getD 0
  have bound : ∀ i ∈ body.demand, σ i < fresh := by
    intro i hi
    have h := closed i hi
    simpa [σ, List.getElem?_eq_getElem h] using live args[i] (List.getElem_mem h)
  have spec : body.eval (caller ∘ σ) = F f (args.map caller) := by
    rw [← implements]
    apply body.congr_env
    intro i hi
    have h := closed i hi
    simp [σ, List.getElem?_map, List.getElem?_eq_getElem h]
  have h := call_correct body σ fresh caller bound
  exact ⟨h.1, h.2.2.trans (by rw [spec, Core.run])⟩

#print axioms checked_reduction
#print axioms inline_call

end Sator.Mir
