import FloatChain

/-! Prove every decoded Wasm instruction for an arbitrary accepted chain.
    A literal at the front of a continuation represents the accumulator. -/
namespace Sator.FloatSource.Machine.Chain
open Binary64

def Arg.wasm : Arg → Ins
  | .first => .read 0
  | .second => .read 1
  | .literal v => .literal (.double v)

def Binary.wasm : Binary → Nat
  | .add => 0xa0
  | .sub => 0xa1
  | .mul => 0xa2
  | .div => 0xa3

def wasm : Action → List Ins
  | .binary op r => [r.wasm,.op op.wasm]
  | .neg => [.op 0x9a]
  | .abs => [.op 0x99]
  | .sqrt => [.op 0x9f]

def run (x y z : Bits) (xs : List Action) := xs.foldl (fun v op => action x y op v) z

theorem run_reverse (x y : Bits) (xs : List Action) :
    run x y x xs.reverse = result x y xs := by
  simp only [run,List.foldl_reverse,result]

def locals (x y : Bits) := (Value.double x :: Value.double y :: Extrema.slots).toArray

theorem wasm_step (fs : Array Func) (x y z : Bits) (op : Action) (tail : List Ins) (n : Nat) :
    execute fs 512 (n+3) (locals x y) (.literal (.double z) :: (wasm op ++ tail)) =
    execute fs 512 (n+3-(wasm op).length) (locals x y) (.literal (.double (action x y op z)) :: tail) := by
  unfold execute
  rw [executeFrom,executeFrom]
  cases op <;> simp only [wasm,List.cons_append,List.nil_append,List.forIn_cons]
  case binary b r => cases b <;> cases r <;> rfl
  all_goals rfl

theorem wasm_run (fs : Array Func) (x y z : Bits) (xs : List Action) (fuel : Nat)
    (enough : xs.length * 2 + 8 ≤ fuel) :
    (execute fs 512 fuel (locals x y)
      (.literal (.double z) :: (xs.flatMap wasm ++ Extrema.publish))).map (fun p => p.2.2) =
      some [.double (observe (run x y z xs))] := by
  induction xs generalizing z fuel with
  | nil =>
    obtain ⟨n,rfl⟩ : ∃ n, fuel = n+8 := ⟨fuel-8,by omega⟩
    let v : Value := if ((if Soft64.equal z z then 1 else 0 : BitVec 32) == 0)
      then .double canonical else .double z
    refine Eq.trans (b := some [v]) (by rfl) ?_
    cases h : isNaN z <;> simp [v,run,Soft64.equal,observe,h]
  | cons op xs ih =>
    rw [List.length_cons] at enough
    obtain ⟨n,rfl⟩ : ∃ n, fuel = n+3 := ⟨fuel-3,by omega⟩
    rw [List.flatMap_cons,List.append_assoc,wasm_step]
    have width : (wasm op).length ≤ 2 := by cases op <;> simp [wasm]
    exact ih _ _ (by omega)

def code (p : Path) : List Ins := .read 0 :: (p.steps.reverse.flatMap wasm ++ Extrema.publish)

theorem code_ok (fs : Array Func) (x y : Bits) (p : Path) :
    (execute fs 512 2000000 (locals x y) (code p)).map (fun t => t.2.2) =
      some [.double (observe (result x y p.steps))] := by
  rw [← run_reverse]
  have bound := p.bound
  have start (tail : List Ins) :
      execute fs 512 2000000 (locals x y) (.read 0 :: tail) =
      execute fs 512 2000000 (locals x y) (.literal (.double x) :: tail) := by
    unfold execute
    rw [executeFrom,executeFrom]
    simp only [List.forIn_cons]
    rfl
  rw [code,start]
  exact wasm_run fs x y x p.steps.reverse 2000000 (by rw [List.length_reverse]; omega)

#print axioms code_ok
end Sator.FloatSource.Machine.Chain
