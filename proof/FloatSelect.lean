import FloatWasm

/-! The F64 Wasm emitter avoids f64.min and f64.max. Their treatment of
    NaNs and equal zeros does not implement SATOR's left-biased tie rule.
    Check the actual local, comparison and select sequences on any stack. -/
namespace Sator.FloatSource.Web
open Binary64 Soft64

private theorem ordered (x y : Bits) (hx : isNaN x = false) (hy : isNaN y = false) :
    (less x y || equal x y) = !less y x := by
  by_cases eq : x = y
  · subst y
    simp [less,equal,hx]
  by_cases same : sign x = sign y
  · have diff : magnitude x ≠ magnitude y := by
      intro h
      apply eq
      apply BitVec.eq_of_toNat_eq
      rw [Bool.eq_iff_iff] at same
      simp only [sign, BitVec.msb_eq_decide, decide_eq_true_eq] at same
      unfold magnitude at h
      have xb := x.isLt
      have yb := y.isLt
      omega
    rcases Nat.lt_or_gt_of_ne diff with lt | gt
    · have n : ¬magnitude y < magnitude x := by omega
      cases a : zero x <;> cases b : zero y <;> cases c : sign y <;>
        simp [less,equal,hx,hy,eq,a,b,same,c,lt,n]
    · have n : ¬magnitude x < magnitude y := by omega
      have lt : magnitude y < magnitude x := gt
      cases a : zero x <;> cases b : zero y <;> cases c : sign y <;>
        simp [less,equal,hx,hy,eq,a,b,same,c,lt,n]
  · cases a : zero x <;> cases b : zero y <;> cases c : sign x <;> cases d : sign y <;>
      simp [less,equal,hx,hy,eq,a,b,c,d] at same ⊢

private theorem reflexive (x : Bits) : equal x x = !isNaN x := by
  simp [equal]

inductive Action where
  | put (i : Nat)
  | readLocal (i : Nat)
  | le | ge | eq | ne | bor | select | quiet

def Action.encode : Action → WasmBytes.Data
  | .put i => save i
  | .readLocal i => load i
  | .le => [0x65]
  | .ge => [0x66]
  | .eq => [0x61]
  | .ne => [0x62]
  | .bor => [0x72]
  | .select => [0x1b]
  | .quiet => constant canonical.toNat

inductive Slot where
  | number (x : Bits)
  | flag (v : Bool)

abbrev Stack := List Slot
abbrev Locals := Nat → Bits

def replaceLocal (ρ : Locals) (i : Nat) (x : Bits) : Locals := fun j => if j == i then x else ρ j

def run : List Action → Locals → Stack → Option (Locals × Stack)
  | [], env, s => some (env,s)
  | .put i :: q, env, .number x :: s => run q (replaceLocal env i x) s
  | .readLocal i :: q, env, s => run q env (.number (env i) :: s)
  | .quiet :: q, env, s => run q env (.number canonical :: s)
  | .eq :: q, env, .number y :: .number x :: s => run q env (.flag (equal x y) :: s)
  | .ne :: q, env, .number y :: .number x :: s => run q env (.flag (!equal x y) :: s)
  | .le :: q, env, .number y :: .number x :: s => run q env (.flag (less x y || equal x y) :: s)
  | .ge :: q, env, .number y :: .number x :: s => run q env (.flag (less y x || equal y x) :: s)
  | .bor :: q, env, .flag y :: .flag x :: s => run q env (.flag (x || y) :: s)
  | .select :: q, env, .flag c :: y :: x :: s => run q env ((if c then x else y) :: s)
  | _, _, _ => none

def choose (i : Nat) (small : Bool) : List Action :=
  [.put (i+1),.put i,.readLocal i,.readLocal (i+1),.readLocal i,.readLocal (i+1),
   if small then .le else .ge, .readLocal (i+1),.readLocal (i+1),.ne,.bor,.select]

def publish (i : Nat) : List Action :=
  [.put i,.readLocal i,.quiet,.readLocal i,.readLocal i,.eq,.select]

theorem publication (i : Nat) (env : Locals) (x : Bits) (s : Stack) :
    normalize i = (publish i).flatMap Action.encode ∧
    run (publish i) env (.number x :: s) =
      some (replaceLocal env i x,.number (observe x) :: s) := by
  constructor
  · simp [normalize,publish,Action.encode,List.append_assoc,canonical]
  · cases h : isNaN x <;> simp [publish,run,replaceLocal,reflexive,observe,h]

theorem selection (small : Bool) (i : Nat) (env : Locals) (x y : Bits) (s : Stack) :
    builtinCode i 64 64 (if small then "min" else "max") =
      some ((choose i small).flatMap Action.encode) ∧
    (run (choose i small ++ publish i) env (.number y :: .number x :: s)).map Prod.snd =
      some (.number (observe (if small then minimum x y else maximum x y)) :: s) := by
  constructor
  · have le : opcode 64 "<=" = some 0x65 := rfl
    have ge : opcode 64 ">=" = some 0x66 := rfl
    cases small <;> simp [builtinCode,le,ge,choose,Action.encode,List.append_assoc]
  · have pub := fun env v => (publication i env v s).2
    cases hx : isNaN x <;> cases hy : isNaN y
    · have xy := ordered x y hx hy
      have yx := ordered y x hy hx
      cases small
      · cases h : less x y <;> simp [choose,run,replaceLocal,reflexive,hy,yx,maximum,hx,h,pub]
      · cases h : less y x <;> simp [choose,run,replaceLocal,reflexive,hy,xy,minimum,hx,h,pub]
    all_goals cases small <;> simp [choose,run,replaceLocal,hy,hx,minimum,maximum,
      less,equal,pub,observe]

end Sator.FloatSource.Web

#print axioms Sator.FloatSource.Web.publication
#print axioms Sator.FloatSource.Web.selection
