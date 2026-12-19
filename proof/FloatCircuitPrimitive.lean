import FloatFormulaStack
import FloatPtxPrimitive
import FloatCircuitFile

/-! Match the selected method in the flat ROM at its actual header and
    absolute instruction addresses. The fetched instructions run with
    the ordinary circuit stack and the same execution limit. -/
namespace Sator.FloatSource.Circuit.Primitive
open Machine.Primitive Binary64

deriving instance DecidableEq for Instruction

def window (rom : Rom) : Nat → List Instruction → Bool
  | _,[] => true
  | pc,i::is => decide (rom[pc]? = some i) && window rom (pc+1) is

def block (ops : List Instruction) (mem : Array Bits) (fuel : Nat) (z : Bits) :=
  ∀ (rom : Rom) (pc : Nat), window rom pc ops →
    execute rom fuel ⟨pc,0,mem,[]⟩ = some z

theorem more {ops : List Instruction} {i : Instruction} {mem : Array Bits} {n : Nat} {z : Bits}
    (next : Array Bits)
    (run : ∀ pc, issue i ⟨pc,0,mem,[]⟩ = some (.inr ⟨pc+1,0,next,[]⟩))
    (tail : block ops next n z) : block (i::ops) mem (n+1) z := by
  intro rom pc h
  simp only [window,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [execute,step]
  simp [h.1,run,tail rom _ h.2]

def rd (i : Nat) : Instruction := ⟨0x20,bits i⟩
def wr (i : Nat) : Instruction := ⟨0x21,bits i⟩
def op (k : Nat) : Instruction := ⟨k,0⟩

def publish : List Instruction :=
  [wr 2,rd 2,⟨0x41,canonical⟩,rd 2,rd 2,op 0x61,op 0x1b,op 11]

theorem publish_ok (x y a b z : Bits) (fuel : Nat) :
    block publish #[x,y,a,b,0,0,z] (fuel+8) (observe z) := by
  unfold publish
  refine more #[x,y,z,b,0,0] (fun _ => rfl) ?_
  refine more #[x,y,z,b,0,0,z] (fun _ => rfl) ?_
  refine more #[x,y,z,b,0,0,z,canonical] (fun _ => rfl) ?_
  refine more #[x,y,z,b,0,0,z,canonical,z] (fun _ => rfl) ?_
  refine more #[x,y,z,b,0,0,z,canonical,z,z] (fun _ => rfl) ?_
  refine more #[x,y,z,b,0,0,z,canonical,Gpu.flag (Soft64.equal z z)] (fun _ => rfl) ?_
  refine more #[x,y,z,b,0,0,Gpu.Primitive.finish z] (fun _ => rfl) ?_
  intro rom pc h
  simp only [window,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [execute,step]
  simp only [h.1]
  rw [← Gpu.Primitive.finish_eq]
  rfl

def arithmetic (k : Nat) := rd 0 :: rd 1 :: op k :: publish

def extrema (small : Bool) :=
  [rd 0,rd 1,wr 3,wr 2,rd 2,rd 3,rd 2,rd 3,op (if small then 0x65 else 0x66),
    rd 3,rd 3,op 0x62,op 0x72,op 0x1b] ++ publish

def chainInput : Machine.Chain.Arg → Instruction
  | .first => rd 0
  | .second => rd 1
  | .literal v => ⟨0x41,v⟩

def chainSteps : Machine.Chain.Action → List Instruction
  | .binary b r => [chainInput r,op b.wasm]
  | .neg => [op 0x9a]
  | .abs => [op 0x99]
  | .sqrt => [op 0x9f]

def chainCode (path : Machine.Chain.Path) :=
  rd 0 :: (path.steps.reverse.flatMap chainSteps ++ publish)

def formulaOps : Machine.Formula.StackOps Instruction :=
  ⟨chainInput,fun o => op o.wasm,fun o => op o.wasm⟩

theorem formulaRules : Machine.Formula.Rules formulaOps block where
  read a x y mem tail n z hx hy room after := by
    refine more _ ?_ after
    intro pc
    cases a <;> simp [formulaOps,chainInput,issue,rd,guard,room,bits,hx,hy,Machine.Chain.Arg.value]
  unary o x mem tail n z after := by
    refine more _ ?_ after
    intro pc
    cases o <;> simp [formulaOps,Machine.Formula.Unary.wasm,op,issue,Gpu.decodeOp,Gpu.Alu.arity,guard,Array.extract_push,Gpu.Alu.eval,Machine.Formula.Unary.apply]
  binary o x y mem tail n z after := by
    refine more _ ?_ after
    intro pc
    cases o <;> simp [formulaOps,Machine.Chain.Binary.wasm,op,issue,Gpu.decodeOp,Gpu.Alu.arity,guard,Array.extract_push,Array.getElem?_push,Gpu.Alu.eval,Machine.Chain.Binary.apply]

theorem formula_ok (plan : Machine.Formula.Plan) (x y : Bits) :
    block (formulaOps.emit plan.tree ++ publish) #[x,y,0,0,0,0] 1999999
      (observe (Machine.Formula.value x y plan.tree)) := by
  have size := plan.size
  obtain ⟨n,h⟩ : ∃ n, 1999999 = n+8+Machine.Formula.cost plan.tree :=
    ⟨1999991-Machine.Formula.cost plan.tree,by omega⟩
  rw [h]
  exact formulaRules.run plan.tree x y _ _ _ _ rfl rfl (by change 6 + _ ≤ _; omega)
    (publish_ok x y 0 0 _ n)

def body : Op → List Instruction
  | .add => arithmetic 0xa0
  | .sub => arithmetic 0xa1
  | .mul => arithmetic 0xa2
  | .div => arithmetic 0xa3
  | .minimum => extrema true
  | .maximum => extrema false
  | .chain p => chainCode p
  | .formula p => formulaOps.emit p.tree ++ publish

theorem select_ok (small : Bool) (x y : Bits) :
    block (extrema small) #[x,y,0,0,0,0] 1999999
      (observe (if small then Soft64.minimum x y else Soft64.maximum x y)) := by
  let a := Gpu.Primitive.ordered small x y
  let b := !Soft64.equal y y
  have same : observe (Gpu.Primitive.pick small x y) =
      observe (if small then Soft64.minimum x y else Soft64.maximum x y) := by
    rw [Gpu.Primitive.pick_eq,Machine.Extrema.observed]
  rw [← same]
  simp only [extrema,List.cons_append,List.nil_append]
  refine more #[x,y,0,0,0,0,x] (fun _ => rfl) ?_
  refine more #[x,y,0,0,0,0,x,y] (fun _ => rfl) ?_
  refine more #[x,y,0,y,0,0,x] (fun _ => rfl) ?_
  refine more #[x,y,x,y,0,0] (fun _ => rfl) ?_
  refine more #[x,y,x,y,0,0,x] (fun _ => rfl) ?_
  refine more #[x,y,x,y,0,0,x,y] (fun _ => rfl) ?_
  refine more #[x,y,x,y,0,0,x,y,x] (fun _ => rfl) ?_
  refine more #[x,y,x,y,0,0,x,y,x,y] (fun _ => rfl) ?_
  refine more #[x,y,x,y,0,0,x,y,Gpu.flag a] (by intro; cases small <;> rfl) ?_
  refine more #[x,y,x,y,0,0,x,y,Gpu.flag a,y] (fun _ => rfl) ?_
  refine more #[x,y,x,y,0,0,x,y,Gpu.flag a,y,y] (fun _ => rfl) ?_
  refine more #[x,y,x,y,0,0,x,y,Gpu.flag a,Gpu.flag b] (fun _ => rfl) ?_
  refine more #[x,y,x,y,0,0,x,y,Gpu.Primitive.either a b] (fun _ => rfl) ?_
  refine more #[x,y,x,y,0,0,Gpu.Primitive.pick small x y] (fun _ => rfl) ?_
  exact publish_ok _ _ _ _ _ 1999977

theorem chain_run (x y z : Bits) (xs : List Machine.Chain.Action)
    (fuel : Nat) (enough : xs.length * 2 + 8 ≤ fuel) :
    block (xs.flatMap chainSteps ++ publish) #[x,y,0,0,0,0,z] fuel
      (observe (Machine.Chain.run x y z xs)) := by
  induction xs generalizing z fuel with
  | nil =>
    obtain ⟨n,rfl⟩ : ∃ n, fuel = n+8 := ⟨fuel-8,by omega⟩
    exact publish_ok x y 0 0 z n
  | cons step xs ih =>
    rw [List.length_cons] at enough
    obtain ⟨n,rfl⟩ : ∃ n, fuel = n+2 := ⟨fuel-2,by omega⟩
    rw [List.flatMap_cons,List.append_assoc]
    cases step with
    | binary b r =>
      refine more #[x,y,0,0,0,0,z,r.value x y] (by intro; cases r <;> rfl) ?_
      refine more _ ?_ (ih (b.apply z (r.value x y)) n (by omega))
      intro; cases b <;> rfl
    | neg => exact more _ (fun _ => rfl) (ih (Soft64.neg z) (n+1) (by omega))
    | abs => exact more _ (fun _ => rfl) (ih (Soft64.abs z) (n+1) (by omega))
    | sqrt => exact more _ (fun _ => rfl) (ih (Soft64.sqrt z) (n+1) (by omega))

theorem body_ok (o : Op) (x y : Bits) :
    block (body o) #[x,y,0,0,0,0] 1999999 (observe (eval o x y)) := by
  cases o
  case formula p => exact formula_ok p x y
  case chain path =>
    have bound := path.bound
    refine more #[x,y,0,0,0,0,x] (fun _ => rfl) ?_
    change block _ _ _ (observe (Machine.Chain.result x y path.steps))
    rw [← Machine.Chain.run_reverse]
    exact chain_run x y x _ _ (by rw [List.length_reverse]; omega)
  case minimum => exact select_ok true x y
  case maximum => exact select_ok false x y
  all_goals
    refine more #[x,y,0,0,0,0,x] (fun _ => rfl) ?_
    refine more #[x,y,0,0,0,0,x,y] (fun _ => rfl) ?_
    refine more _ ?_ (publish_ok x y 0 0 _ 1999988)
    intro; rfl

def accepts (p : Program) (o : Op) : Bool :=
  match p.rom[p.entry]? with
  | some ⟨0xf0,h⟩ => p.params == [0x7c,0x7c] && h.toNat / 2^24 == 2 &&
      h.toNat / 2^16 % 256 == 4 && window p.rom (h.toNat % 65536) (body o)
  | _ => false

theorem run_ok {p : Program} {o : Op} (ok : accepts p o) (x y : Bits) :
    run p [x.toNat,y.toNat] = some (observe (eval o x y)) := by
  unfold accepts at ok
  split at ok
  all_goals try contradiction
  rename_i h header
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨params,arity⟩,slots⟩,code⟩ := ok
  have start : step p.rom ⟨p.entry,0,#[x,y],[]⟩ =
      some (.inr ⟨h.toNat % 65536,0,#[x,y,0,0,0,0],[]⟩) := by
    simp only [step,header]
    change issue ⟨0xf0,h⟩ ⟨p.entry,0,#[x,y],[]⟩ = _
    simp only [issue,arity,slots]
    rfl
  simp [run,params,guard,x.isLt,y.isLt,bits]
  rw [execute,start]
  exact body_ok o x y _ _ code

def check (library : WasmBytes.Data) (sources : List String) (name : String)
    (wasm image : WasmBytes.Data) : Bool :=
  match build name wasm with
  | none => false
  | some p => wrapper name p ++ library == image && checkWith (accepts p) sources name wasm

theorem sound {library wasm image : WasmBytes.Data} {sources : List String} {name : String}
    (ok : check library sources name wasm image) :
    ∃ book id f o p, read sources [] = .ok book ∧ book.defs[id]? = some f ∧
      f.decl.name = name ∧ f.decl.ret = 64 ∧ Web.image book name id = some wasm ∧
      (∃ a b, f.decl.args = [(a,64),(b,64)] ∧ a ≠ b ∧ f.body = .ret (expression o a b)) ∧
      build name wasm = some p ∧ wrapper name p ++ library = image ∧
      ∀ x y : Bits, applyMethod book.defs f [x.toNat,y.toNat] = .ok (eval o x y).toNat ∧
        Machine.runModule wasm name [x.toNat,y.toNat] = some (.double (observe (eval o x y))) ∧
        run p [x.toNat,y.toNat] = some (observe (eval o x y)) := by
  unfold check at ok
  split at ok
  · contradiction
  rename_i p plan
  obtain ⟨text,accepted⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨book,id,f,o,gate,source,root,named,ret,bytes,expr,both⟩ := sound_with accepted
  exact ⟨book,id,f,o,p,source,root,named,ret,bytes,expr,plan,beq_iff_eq.mp text,
    fun x y => ⟨(both x y).1,(both x y).2,run_ok gate x y⟩⟩

#print axioms sound
end Sator.FloatSource.Circuit.Primitive
