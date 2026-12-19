import OperaTypes

/-! Capacity of the scratch buffer in opera/wasm.sator for all checked
    schedules, including parameters and large local indices. -/
namespace Sator.OperaWasm
open Core Target WasmBytes

theorem local_size (i : Nat) (small : i < 50000) : (uint i).length ≤ 3 := by
  have last : i / 128 / 128 < 128 := by omega
  rw [uint,ucode]
  split
  · simp
  · rw [ucode]
    split
    · simp
    · simp [ucode,last]

private theorem guard_size (ts : List Ty) (n : Nat) (limit : n + ts.length ≤ 1000) :
    (prologue ts n).length ≤ 11 * ts.length := by
  induction ts generalizing n with
  | nil => simp [prologue]
  | cons t ts ih =>
    rw [List.length_cons] at limit
    have tail := ih (n+1) (by omega)
    have ix := local_size n (by omega)
    cases t <;> simp only [prologue,guardBytes,encode,List.length_append,
      List.length_cons,List.length_nil] <;> omega

private theorem instr_size (i : Inst) {Γ : Ctx} {n : Nat} {t : Ty}
    (bound : Below Γ n) (small : n < 50000) (ok : infer noImports Γ i = some t) :
    ((stackCode i).flatMap encode).length ≤ 13 := by
  have fits (j : Nat) (u : Ty) (h : Γ j = some u) :=
    local_size j (Nat.lt_trans (bound j u h) small)
  cases i with
  | word v => simpa [stackCode] using
      Nat.le_trans (instruction_length (.const v)) (show 6 ≤ 13 by decide)
  | boolean b => simpa [stackCode] using
      Nat.le_trans (instruction_length (.const (bit b))) (show 6 ≤ 13 by decide)
  | call => simp [infer,noImports] at ok
  | select c a b =>
    simp only [infer] at ok
    split at ok
    · rename_i h
      have g := fits c _ h.1
      have y := fits a _ ok
      have z := fits b _ (h.2.symm.trans ok)
      simp [stackCode,encode]
      omega
    · contradiction
  | binary op a b =>
    cases h : Γ a with
    | none => simp [infer,h] at ok
    | some u =>
      have hb : Γ b = some u := by
        apply Classical.byContradiction
        intro bad
        simp [infer,h,bad] at ok
      have x := fits a u h
      have y := fits b u hb
      simp [stackCode,encode]
      omega

private theorem code_size (code : List Inst) {Γ Δ : Ctx} {n : Nat}
    (bound : Below Γ n) (limit : n + code.length ≤ 50000)
    (ok : check noImports code n Γ = some Δ) :
    ((emitStack code n).flatMap encode).length ≤ 17 * code.length := by
  induction code generalizing Γ n with
  | nil => simp [emitStack]
  | cons i code ih =>
    cases h : infer noImports Γ i with
    | none => simp [check,h] at ok
    | some t =>
      rw [List.length_cons] at limit
      have x := instr_size i bound (by omega) h
      have y := ih (additional bound t) (by omega) (by simpa [check,h] using ok)
      have z := local_size n (by omega)
      rw [emitStack,List.flatMap_append,List.flatMap_cons,encode]
      simp only [List.length_append,List.length_cons]
      omega

theorem scratch_capacity (types : List Ty) (code : List Inst) (r : Nat)
    {Δ : Ctx} {out : Ty} (params : types.length ≤ 1000)
    (slots : types.length + code.length ≤ 50000)
    (ok : check noImports code types.length (context types) = some Δ)
    (result : Δ r = some out) :
    (body types code r).length ≤ 16 + types.length * 11 + code.length * 17 ∧
    16 + types.length * 11 + code.length * 17 < 2^32 := by
  have room := (checked_bounds code (arguments types) slots ok).2.1 r out result
  have last := local_size r (by omega)
  have sz := code_size code (arguments types) slots ok
  have p := guard_size types 0 (by omega)
  have ls := uint_length code.length
  rw [body,locals,instructions,List.flatMap_append,List.flatMap_cons,encode,List.flatMap_nil]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

end Sator.OperaWasm

#print axioms Sator.OperaWasm.scratch_capacity
