import FloatFormulaStack
import FloatX86Ops
import FloatCircuitPrimitive

/-! Check a complete ELF, decode its selected entry and prove the
    grouped SSE2 execution for every pair of input bit patterns. -/
namespace Sator.FloatSource.X64.Primitive
open Machine.Primitive Binary64

deriving instance DecidableEq for Group

def window (code : Array Group) : Nat → List Group → Bool
  | _,[] => true
  | ip,g::gs => decide (code[ip]? = some g) && window code (ip+1) gs

def block (ops : List Group) (stack : Array Bits) (fuel : Nat) (z : Bits) :=
  ∀ (code : Array Group) (ip : Nat), window code ip ops →
    execute code fuel ⟨ip,0,stack,[]⟩ = some z

theorem more {ops : List Group} {g : Group} {stack : Array Bits} {n : Nat} {z : Bits}
    (next : Array Bits)
    (run : ∀ ip, step g ⟨ip,0,stack,[]⟩ = some (.inr ⟨ip+1,0,next,[]⟩))
    (tail : block ops next n z) : block (g::ops) stack (n+1) z := by
  intro code ip h
  simp only [window,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [execute]
  simp [h.1,run,tail code _ h.2]

def rd (i : Nat) := Group.localSlot false (8*i)
def wr (i : Nat) := Group.localSlot true (8*i)

def publish : List Group :=
  [wr 2,rd 2,.imm canonical,rd 2,rd 2,.ucomisd false 0x94 0x9b 0x20,.cmov,.ret]

theorem cmov (x y a b u v c : Bits) (ip : Nat) :
    step .cmov ⟨ip,0,#[x,y,a,b,0,0,u,v,c],[]⟩ =
      some (.inr ⟨ip+1,0,#[x,y,a,b,0,0,if c == 0 then v else u],[]⟩) := by
  simp [step,guard]
  split <;> rfl

theorem publish_ok (x y a b z : Bits) (fuel : Nat) :
    block publish #[x,y,a,b,0,0,z] (fuel+8) (observe z) := by
  unfold publish
  refine more #[x,y,z,b,0,0] (fun _ => rfl) ?_
  refine more #[x,y,z,b,0,0,z] (fun _ => rfl) ?_
  refine more #[x,y,z,b,0,0,z,canonical] (fun _ => rfl) ?_
  refine more #[x,y,z,b,0,0,z,canonical,z] (fun _ => rfl) ?_
  refine more #[x,y,z,b,0,0,z,canonical,z,z] (fun _ => rfl) ?_
  refine more #[x,y,z,b,0,0,z,canonical,Gpu.flag (Soft64.equal z z)] ?_ ?_
  · intro ip
    have cmp : compareDouble z z 0x94 0x9b 0x20 = some (Gpu.flag (Soft64.equal z z)) :=
      comparisons z z 0 .feq (by simp)
    simp [step,cmp]
  refine more #[x,y,z,b,0,0,Gpu.Primitive.finish z] (cmov _ _ _ _ _ _ _) ?_
  intro code ip h
  simp only [window,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [execute]
  simp only [h.1]
  rw [← Gpu.Primitive.finish_eq]
  rfl

def arithmetic (k : Nat) := rd 0 :: rd 1 :: Group.binary k :: publish

def extrema (small : Bool) :=
  [rd 0,rd 1,wr 3,wr 2,rd 2,rd 3,rd 2,rd 3,.ucomisd small 0x93 0x89 0xf8,
    rd 3,rd 3,.ucomisd false 0x95 0x9a 8,.binary 9,.cmov] ++ publish

def chainInput : Machine.Chain.Arg → Group
  | .first => rd 0
  | .second => rd 1
  | .literal v => .imm v

def chainOp : Machine.Chain.Binary → Group
  | .add => .binary 0x58
  | .sub => .binary 0x5c
  | .mul => .binary 0x59
  | .div => .binary 0x5e

def chainSteps : Machine.Chain.Action → List Group
  | .binary b r => [chainInput r,chainOp b]
  | .neg => [.unary 0x7f]
  | .abs => [.unary 0x77]
  | .sqrt => [.unary 0x51]

def chainCode (path : Machine.Chain.Path) :=
  rd 0 :: (path.steps.reverse.flatMap chainSteps ++ publish)

def formulaOps : Machine.Formula.StackOps Group :=
  ⟨chainInput,fun o => match o with
    | .neg => .unary 0x7f
    | .abs => .unary 0x77
    | .sqrt => .unary 0x51,chainOp⟩

theorem formulaRules : Machine.Formula.Rules formulaOps block where
  read a x y mem tail n z hx hy room after := by
    refine more _ ?_ after
    intro pc
    cases a <;> simp [formulaOps,chainInput,step,rd,guard,room,hx,hy,Machine.Chain.Arg.value]
  unary o x mem tail n z after := by
    refine more _ ?_ after
    intro pc
    cases o <;> simp [formulaOps,step,unary,Machine.Formula.Unary.apply] <;> rfl
  binary o x y mem tail n z after := by
    refine more _ ?_ after
    intro pc
    cases o <;> simp [formulaOps,chainOp,step,binary,Machine.Chain.Binary.apply]

theorem formula_ok (plan : Machine.Formula.Plan) (x y : Bits) :
    block (formulaOps.emit plan.tree ++ publish) #[x,y,0,0,0,0] 1999999
      (observe (Machine.Formula.value x y plan.tree)) := by
  have size := plan.size
  obtain ⟨n,h⟩ : ∃ n, 1999999 = n+8+Machine.Formula.cost plan.tree :=
    ⟨1999991-Machine.Formula.cost plan.tree,by omega⟩
  rw [h]
  exact formulaRules.run plan.tree x y _ _ _ _ rfl rfl (by change 6 + _ ≤ _; omega)
    (publish_ok x y 0 0 _ n)

def body : Op → List Group
  | .add => arithmetic 0x58
  | .sub => arithmetic 0x5c
  | .mul => arithmetic 0x59
  | .div => arithmetic 0x5e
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
  refine more #[x,y,x,y,0,0,x,y,Gpu.flag a] ?_ ?_
  · intro ip
    have cmp : compareDouble (if small then y else x) (if small then x else y) 0x93 0x89 0xf8 =
        some (Gpu.flag a) := by
      cases small
      · exact comparisons x y 0 .fge (by simp)
      · exact comparisons x y 0 .fle (by simp)
    simp [step,cmp]
  refine more #[x,y,x,y,0,0,x,y,Gpu.flag a,y] (fun _ => rfl) ?_
  refine more #[x,y,x,y,0,0,x,y,Gpu.flag a,y,y] (fun _ => rfl) ?_
  refine more #[x,y,x,y,0,0,x,y,Gpu.flag a,Gpu.flag b] ?_ ?_
  · intro ip
    have cmp : compareDouble y y 0x95 0x9a 8 = some (Gpu.flag b) :=
      comparisons y y 0 .fne (by simp)
    simp [step,cmp]
  refine more #[x,y,x,y,0,0,x,y,Gpu.Primitive.either a b] ?_ ?_
  · intro ip
    have bor (u v : Bool) : binary (Gpu.flag u) (Gpu.flag v) 9 =
        some (Gpu.Primitive.either u v) := by
      cases u <;> cases v <;> decide
    simp [step,bor]
  refine more #[x,y,x,y,0,0,Gpu.Primitive.pick small x y] (cmov _ _ _ _ _ _ _) ?_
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

def accepts (image : Bytes) (o : Op) : Bool :=
  match decode image 2 with
  | none => false
  | some (ip,code) =>
    match code[ip]? with
    | some (.enter back reserve slots start) =>
      back == 16 && reserve == 32 && slots == 4 && unpack image 152 8 == 0 && window code start (body o)
    | _ => false

theorem inputs (x y : Bits) : argumentsFit 0 [x.toNat,y.toNat] = some () := by
  simp [argumentsFit,List.zipIdx_cons,List.forIn_cons,guard,x.isLt,y.isLt]

theorem launch_ok (ip : Nat) (code : Array Group) (x y : Bits)
    (exec : Array Group → State → Option Bits) :
    launch 0 [x.toNat,y.toNat] (some (ip,code)) exec = exec code ⟨ip,0,#[x,y],[]⟩ := by
  simp [launch,guard,inputs]

theorem enter {code : Array Group} {ip start : Nat}
    (header : code[ip]? = some (.enter 16 32 4 start)) (fuel : Nat) (x y : Bits) :
    execute code (fuel+1) ⟨ip,0,#[x,y],[]⟩ =
      execute code fuel ⟨start,0,#[x,y,0,0,0,0],[]⟩ := by
  rw [execute]
  simp only [header]
  rfl

theorem layout {image : Bytes} {o : Op} (ok : accepts image o) :
    ∃ ip code start, decode image 2 = some (ip,code) ∧ unpack image 152 8 = 0 ∧
      code[ip]? = some (.enter 16 32 4 start) ∧ window code start (body o) := by
  unfold accepts at ok
  split at ok
  · contradiction
  rename_i ip code decoded
  split at ok
  all_goals try contradiction
  rename_i back reserve slots start header
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,mask⟩,seq⟩ := ok
  exact ⟨ip,code,start,decoded,mask,header,seq⟩

theorem run_ok {image : Bytes} {o : Op} (ok : accepts image o) (x y : Bits) :
    run image [x.toNat,y.toNat] = some (observe (eval o x y)) := by
  obtain ⟨ip,code,start,decoded,mask,header,seq⟩ := layout ok
  have found : decode image [x.toNat,y.toNat].length = some (ip,code) := decoded
  rw [run,mask,found,launch_ok]
  exact (enter header 1999999 x y).trans (body_ok o x y code start seq)

def check (sources : List String) (name : String) (wasm image : Bytes) : Bool :=
  match Circuit.build name wasm with
  | none => false
  | some p => Native.file p == some image &&
      checkWith (fun o => Circuit.Primitive.accepts p o && accepts image o) sources name wasm

theorem sound {wasm image : Bytes} {sources : List String} {name : String}
    (ok : check sources name wasm image) :
    ∃ book id f o p, read sources [] = .ok book ∧ book.defs[id]? = some f ∧
      f.decl.name = name ∧ f.decl.ret = 64 ∧ Web.image book name id = some wasm ∧
      (∃ a b, f.decl.args = [(a,64),(b,64)] ∧ a ≠ b ∧ f.body = .ret (expression o a b)) ∧
      Circuit.build name wasm = some p ∧ Native.file p = some image ∧
      ∀ x y : Bits, applyMethod book.defs f [x.toNat,y.toNat] = .ok (eval o x y).toNat ∧
        Machine.runModule wasm name [x.toNat,y.toNat] = some (.double (observe (eval o x y))) ∧
        Circuit.run p [x.toNat,y.toNat] = some (observe (eval o x y)) ∧
        run image [x.toNat,y.toNat] = some (observe (eval o x y)) := by
  unfold check at ok
  split at ok
  · contradiction
  rename_i p plan
  obtain ⟨text,accepted⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨book,id,f,o,gate,source,root,named,ret,bytes,expr,both⟩ := sound_with accepted
  obtain ⟨flat,native⟩ := Bool.and_eq_true_iff.mp gate
  exact ⟨book,id,f,o,p,source,root,named,ret,bytes,expr,plan,beq_iff_eq.mp text,
    fun x y => ⟨(both x y).1,(both x y).2,Circuit.Primitive.run_ok flat x y,run_ok native x y⟩⟩

#print axioms sound
end Sator.FloatSource.X64.Primitive
