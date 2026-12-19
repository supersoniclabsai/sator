import Calling

/-! Effects of the two scalar x86-64 bodies and their argument copies.
    The accumulator decoder operates on word slots. A register body can
    modify only scratch slots inside the private frame. -/
namespace Sator.FrameSafety
open Core Laws Leaf RegisterBytes

theorem setup (abi : Abi) (slots i j r : Nat) (ts : List Ty) (f : Calling.Frame)
    (outer : i + ts.length ≤ j) (ne : r ≠ 0) :
    let g := Calling.install abi slots ts i f
    g.mem (4*j) = f.mem (4*j) ∧ g.regs r = f.regs r := by
  induction ts generalizing i f with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    rw [List.length_cons] at outer
    have diff : 4*j ≠ 4*i := by omega
    have h := ih (i+1) (Calling.move abi slots i f t) (by omega)
    simp only [Calling.install]
    exact ⟨h.1.trans (by simp [Calling.move, Calling.save, put, diff]),
      h.2.trans (by simp [Calling.move, Calling.save, put, ne])⟩

theorem frame (code : List Inst) (n r j : Nat) (cached : Option Nat) (s : Target.CPU)
    (outer : n + code.length ≤ j) :
    ((emitBody code n r cached).foldl Target.machine s).mem j = s.mem j := by
  induction code generalizing n cached s with
  | nil => rw [emitBody]; split <;> rfl
  | cons i rest ih =>
    rw [List.length_cons] at outer
    have ne : j ≠ n := by omega
    simp only [emitBody, List.foldl_append, List.foldl_cons]
    rw [ih _ _ _ (by omega)]
    simp only [Target.machine, put, ne, ↓reduceIte]
    cases i with
    | binary op a b => by_cases cache : cached = some a <;> simp [cache, Target.xcode, Target.machine]
    | _ => rfl

theorem other {d r : Nat} (dest : volatile d) (keep : volatile r = false) : r ≠ d := by
  intro eq
  subst r
  rw [dest] at keep
  contradiction

theorem step_safe (s g : State) (i : Ins) (n slots r j : Nat) (valid : allowed n slots i)
    (keep : volatile r = false) (outside : j < n ∨ slots ≤ j)
    (ok : step none ⟨false,false⟩ s i = some g) :
    g.regs r = s.regs r ∧ g.frame j = s.frame j := by
  cases i with
  | load d k =>
    simp [allowed] at valid
    cases h : s.frame k with
    | none => simp [step,h] at ok
    | some v =>
      simp [step,h] at ok
      subst g
      simp [State.write,put,other valid.1 keep]
  | store src k =>
    simp [allowed] at valid
    have ne : j ≠ k := by omega
    simp [step] at ok
    subst g
    simp [put,ne]
  | mov d a =>
    simp [allowed] at valid
    simp [step] at ok
    subst g
    simp [State.write,put,other valid.1 keep]
  | alu op d l a =>
    simp [allowed] at valid
    simp [step] at ok
    subst g
    simp [put,other valid.1.1.2 keep]
  | cmp l a =>
    simp [step] at ok
    subst g
    exact ⟨rfl,rfl⟩
  | setcc op d =>
    simp [allowed] at valid
    cases cmp : s.compared with
    | none => simp [step,valid.1,cmp] at ok
    | some p =>
      simp [step,valid.1,cmp] at ok
      subst g
      simp [State.write,put,other valid.2 keep]
  | cmov op d a =>
    simp [allowed] at valid
    cases cmp : s.compared with
    | none => simp [step,valid.1.1,cmp] at ok
    | some p =>
      simp [step,valid.1.1,cmp] at ok
      subst g
      simp [State.write,put,other valid.1.2 keep]

theorem run_safe (s g : State) (n slots r j : Nat) (xs : List Ins)
    (valid : ∀ i ∈ xs, allowed n slots i) (keep : volatile r = false)
    (outside : j < n ∨ slots ≤ j)
    (ok : RegisterBytes.run none [] s xs = some g) :
    g.regs r = s.regs r ∧ g.frame j = s.frame j := by
  induction xs generalizing s with
  | nil => simp [RegisterBytes.run] at ok; subst g; exact ⟨rfl,rfl⟩
  | cons i is ih =>
    have emp : advance [] i = [] := by cases i <;> rfl
    rw [RegisterBytes.run,emp] at ok
    cases h : step none ⟨false,false⟩ s i with
    | none => simp [h] at ok
    | some m =>
      have rest := ih m (fun x hx => valid x (by simp [hx])) (by simpa [h] using ok)
      have one := step_safe s m i n slots r j (valid i (by simp)) keep outside h
      exact ⟨rest.1.trans one.1,rest.2.trans one.2⟩

def BodySafe (b : Body) (plan : Native.Plan) (raw : List Nat) : Prop :=
  match plan with
  | .stack =>
    ∀ (s : Target.CPU) (tail : List Nat),
      ∃ g, X86.runBytes (Certificate.instructions b).length (raw ++ tail) s = some (g,tail) ∧
        ∀ j ≥ b.arity + b.code.length, g.mem j = s.mem j
  | .registers _ =>
    let slots := b.arity + b.code.length
    ∃ program, RegisterBytes.decode b.arity slots raw = some program ∧
      (∀ i ∈ program, allowed b.arity slots i) ∧
      ∀ args s, ∃ g, RegisterBytes.run none [] (start b.arity args s) program = some g ∧
        (∀ r, volatile r = false → g.regs r = s.regs r) ∧
        (∀ j, j < b.arity ∨ slots ≤ j → g.frame j = (start b.arity args s).frame j)

theorem body_safe {ts : List Ty} {out : Ty} {source b : Body} {plan : Native.Plan}
    {raw : List Nat} (valid : Certificate.Valid ts out source b)
    (code : Native.Certified plan b raw) : BodySafe b plan raw := by
  cases plan with
  | stack =>
    change Certificate.machineBytes b = raw at code
    subst raw
    have ready := (Bool.and_eq_true _ _).mp valid.frame
    intro s tail
    exact ⟨_, X86.runs (Certificate.instructions b) s tail (Certificate.fits ready.2),
      fun j bound => frame b.code b.arity b.output j none s bound⟩
  | registers hs =>
    let slots := b.arity + b.code.length
    have total (args : Env) (s : Initial) :
        eval none [] b.arity slots raw args s = some (result b args) := by
      rw [← no_trusted_hints hs, code standard args s, Native.standard_schedule]
      rfl
    cases decoding : RegisterBytes.decode b.arity slots raw with
    | none =>
      have h := total (fun _ => 0) ⟨fun _ => 0,none⟩
      simp [eval,decoding] at h
    | some xs =>
      have safe := permitted_decode decoding
      refine ⟨xs, decoding, safe, ?_⟩
      intro args s
      cases h : RegisterBytes.run none [] (start b.arity args s) xs with
      | none =>
        have bad := total args s
        simp [eval,decoding,h] at bad
      | some g =>
        refine ⟨g,rfl,?_,?_⟩
        · intro r keep
          exact (run_safe _ _ _ _ r slots xs safe keep (.inr (Nat.le_refl _)) h).1
        · intro j out
          exact (run_safe _ _ _ _ 4 j xs safe (by decide) out h).2

def SetupSafe (ts : List Ty) : Prop :=
  ∀ abi slots f j r, ts.length ≤ slots → slots ≤ j → r ≠ 0 →
    let g := Calling.install abi slots ts 0 f
    g.mem (4*j) = f.mem (4*j) ∧ g.regs r = f.regs r

theorem setup_safe (ts : List Ty) : SetupSafe ts := by
  intro abi slots f j r fit outer ne
  exact setup abi slots 0 j r ts f (by omega) ne

#print axioms body_safe
#print axioms setup
#print axioms frame
#print axioms run_safe
end Sator.FrameSafety
