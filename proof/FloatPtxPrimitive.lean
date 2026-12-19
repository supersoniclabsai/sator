import FloatFormulaPtx
import FloatPrimitive
import FloatPtxBatch

/-! Universal binary64 review for the actual PTX schedule. The first
    five registers suffice for a direct primitive. Preserve an arbitrary
    tail throughout execution, including the real 256-register frame. -/

namespace Sator.FloatSource.Gpu.Primitive
open Binary64 Machine.Primitive

def finish (z : Bits) : Bits := if flag (Soft64.equal z z) == 0 then canonical else z

def publish : List Step :=
  [.write 2 0,.read 0 2,.literal 1 (.double canonical),.read 2 2,.read 3 2,
   .compute .feq 2,.compute .choose 0]

def alu (op : Alu) : List Step := [.read 0 0,.read 1 1,.compute op 0] ++ publish

def extrema (small : Bool) : List Step :=
  [.read 0 0,.read 1 1,.write 3 1,.write 2 0,.read 0 2,.read 1 3,.read 2 2,.read 3 3,
   .compute (if small then .fle else .fge) 2,.read 3 3,.read 4 3,.compute .fne 3,
   .compute .bor 2,.compute .choose 0] ++ publish

def chainInput : Machine.Chain.Arg → Step
  | .first => .read 1 0
  | .second => .read 1 1
  | .literal v => .literal 1 (.double v)

def chainAlu : Machine.Chain.Binary → Alu
  | .add => .fadd
  | .sub => .fsub
  | .mul => .fmul
  | .div => .fdiv

def chainSteps : Machine.Chain.Action → List Step
  | .binary b r => [chainInput r,.compute (chainAlu b) 0]
  | .neg => [.compute .neg 0]
  | .abs => [.compute .abs 0]
  | .sqrt => [.compute .sqrt 0]

def chainCode (path : Machine.Chain.Path) :=
  Step.read 0 0 :: (path.steps.reverse.flatMap chainSteps ++ publish)

def method (op : Op) : Method :=
  ⟨[0x7c,0x7c],6,match op with
    | .add => alu .fadd
    | .sub => alu .fsub
    | .mul => alu .fmul
    | .div => alu .fdiv
    | .minimum => extrema true
    | .maximum => extrema false
    | .formula plan => Formula.emitAt 0 plan.tree ++ publish
    | .chain path => chainCode path⟩

def choose (a b : Bool) (x y : Bits) : Bits :=
  if (((flag a).setWidth 32 ||| (flag b).setWidth 32).setWidth 64 == 0) then y else x

def pick (small : Bool) (x y : Bits) : Bits :=
  choose (if small then Soft64.less x y || Soft64.equal x y else Soft64.less y x || Soft64.equal x y)
    (!Soft64.equal y y) x y

def atRegs (x y u v a b c d e : Bits) (t : List Bits) : Frame :=
  ⟨#[x,y,u,v,0,0],⟨a::b::c::d::e::t⟩⟩

theorem load2 (p : Program) (x y : Bits) (t : List Bits) (rest : List Step) :
    execute p 512 2000000 (atRegs x y 0 0 0 0 0 0 0 t) (.read 0 0 :: .read 1 1 :: rest) =
    execute p 512 1999998 (atRegs x y 0 0 x y 0 0 0 t) rest := by
  conv => lhs; rw [execute]; simp only [List.forIn_cons]
  conv => rhs; rw [execute]
  rfl

theorem write2 (p : Program) (x y : Bits) (t : List Bits) (rest : List Step) :
    execute p 512 1999998 (atRegs x y 0 0 x y 0 0 0 t) (.write 3 1 :: .write 2 0 :: rest) =
    execute p 512 1999996 (atRegs x y x y x y 0 0 0 t) rest := by
  conv => lhs; rw [execute]; simp only [List.forIn_cons]
  conv => rhs; rw [execute]
  rfl

theorem initial (op : Op) (x y : Bits) :
    frame (method op) [x,y] = atRegs x y 0 0 0 0 0 0 0 (List.replicate 251 0) := by rfl

theorem load4 (p : Program) (x y : Bits) (t : List Bits) (rest : List Step) :
    execute p 512 1999996 (atRegs x y x y x y 0 0 0 t)
      (.read 0 2 :: .read 1 3 :: .read 2 2 :: .read 3 3 :: rest) =
    execute p 512 1999992 (atRegs x y x y x y x y 0 t) rest := by
  conv => lhs; rw [execute]; simp only [List.forIn_cons]
  conv => rhs; rw [execute]
  rfl

def ordered (small : Bool) (x y : Bits) :=
  if small then Soft64.less x y || Soft64.equal x y else Soft64.less y x || Soft64.equal x y

theorem compare (p : Program) (small : Bool) (x y : Bits) (t : List Bits) (rest : List Step) :
    execute p 512 1999992 (atRegs x y x y x y x y 0 t)
      (.compute (if small then .fle else .fge) 2 :: .read 3 3 :: .read 4 3 :: rest) =
    execute p 512 1999989 (atRegs x y x y x y (flag (ordered small x y)) y y t) rest := by
  conv => lhs; rw [execute]; simp only [List.forIn_cons]
  conv => rhs; rw [execute]
  cases small <;> rfl

def either (a b : Bool) : Bits := ((flag a).setWidth 32 ||| (flag b).setWidth 32).setWidth 64

theorem select (p : Program) (small : Bool) (x y : Bits) (t : List Bits) (rest : List Step) :
    execute p 512 1999989 (atRegs x y x y x y (flag (ordered small x y)) y y t)
      (.compute .fne 3 :: .compute .bor 2 :: .compute .choose 0 :: rest) =
    execute p 512 1999986 (atRegs x y x y (pick small x y) y
      (either (ordered small x y) (!Soft64.equal y y)) (flag (!Soft64.equal y y)) y t) rest := by
  conv => lhs; rw [execute]; simp only [List.forIn_cons]
  conv => rhs; rw [execute]
  rfl

theorem prepare (p : Program) (n : Nat) (x y u v a b c d e : Bits) (t : List Bits) (rest : List Step) :
    execute p 512 (n+3) (atRegs x y u v a b c d e t)
      (.write 2 0 :: .read 0 2 :: .literal 1 (.double canonical) :: rest) =
    execute p 512 n (atRegs x y a v a canonical c d e t) rest := by
  conv => lhs; rw [execute]; simp only [List.forIn_cons]
  conv => rhs; rw [execute]
  rfl

theorem publish_ok (p : Program) (n : Nat) (x y u v a b c d e : Bits) (t : List Bits) :
    (execute p 512 (n+7) (atRegs x y u v a b c d e t) publish).bind (fun r => r.2.regs[0]?) =
    some (finish a) := by
  unfold publish
  rw [prepare]
  rfl

theorem arith (p : Program) (x y : Bits) (t : List Bits) (o : Alu) (z : Bits)
    (h : o.eval x y 0 = some z) :
    execute p 512 1999998 (atRegs x y 0 0 x y 0 0 0 t) (.compute o 0 :: publish) =
    execute p 512 1999997 (atRegs x y 0 0 z y 0 0 0 t) publish := by
  have evalStep : o.eval (((atRegs x y 0 0 x y 0 0 0 t).regs[0]?).getD 0)
      (((atRegs x y 0 0 x y 0 0 0 t).regs[0+1]?).getD 0)
      (((atRegs x y 0 0 x y 0 0 0 t).regs[0+2]?).getD 0) = some z := h
  conv => lhs; rw [execute,List.forIn_cons]; simp only [evalStep]
  conv => rhs; rw [execute]
  rfl

theorem compute (p : Program) (x y : Bits) (t : List Bits) (o : Alu) (z : Bits)
    (h : o.eval x y 0 = some z) :
    (execute p 512 2000000 (atRegs x y 0 0 0 0 0 0 0 t) (alu o)).bind (fun r => r.2.regs[0]?) =
    some (finish z) := by
  change (execute p 512 2000000 _ (.read 0 0 :: .read 1 1 :: .compute o 0 :: publish)).bind _ = _
  rw [load2,arith _ _ _ _ _ _ h]
  exact publish_ok p 1999990 _ _ _ _ _ _ _ _ _ _

theorem select_ok (p : Program) (x y : Bits) (t : List Bits) (small : Bool) :
    (execute p 512 2000000 (atRegs x y 0 0 0 0 0 0 0 t) (extrema small)).bind (fun r => r.2.regs[0]?) =
    some (finish (pick small x y)) := by
  simp only [extrema,List.cons_append,List.nil_append]
  rw [load2,write2,load4,compare,select]
  exact publish_ok p 1999979 _ _ _ _ _ _ _ _ _ _

theorem finish_eq (z : Bits) : finish z = observe z := by
  cases h : isNaN z <;> simp [observe,finish,Soft64.equal,flag,h]

theorem pick_eq (small : Bool) (x y : Bits) : pick small x y = Machine.Extrema.pick small x y := by
  unfold pick choose Machine.Extrema.pick Machine.Extrema.takeY
  cases (if small then Soft64.less x y || Soft64.equal x y else Soft64.less y x || Soft64.equal x y) <;>
    cases (!Soft64.equal y y) <;> rfl

/-- Register zero holds the accumulator. A binary operation overwrites
    register one, while a unary operation leaves it untouched. -/
def scratch (x y old : Bits) : Machine.Chain.Action → Bits
  | .binary _ r => r.value x y
  | _ => old

theorem chain_step (p : Program) (x y z w : Bits) (t : List Bits)
    (op : Machine.Chain.Action) (tail : List Step) (n : Nat) :
    execute p 512 (n+2) (atRegs x y 0 0 z w 0 0 0 t) (chainSteps op ++ tail) =
    execute p 512 (n+2-(chainSteps op).length)
      (atRegs x y 0 0 (Machine.Chain.action x y op z) (scratch x y w op) 0 0 0 t) tail := by
  rw [execute,execute]
  cases op <;> simp only [chainSteps,List.cons_append,List.nil_append,List.forIn_cons]
  case binary b r => cases b <;> cases r <;> rfl
  all_goals rfl

theorem chain_run (p : Program) (x y z w : Bits) (t : List Bits)
    (xs : List Machine.Chain.Action) (fuel : Nat) (enough : xs.length * 2 + 7 ≤ fuel) :
    (execute p 512 fuel (atRegs x y 0 0 z w 0 0 0 t)
      (xs.flatMap chainSteps ++ publish)).bind (fun f => f.2.regs[0]?) =
    some (finish (Machine.Chain.run x y z xs)) := by
  induction xs generalizing z w fuel with
  | nil =>
    obtain ⟨n,rfl⟩ : ∃ n, fuel = n+7 := ⟨fuel-7,by omega⟩
    exact publish_ok p n x y 0 0 z w 0 0 0 t
  | cons op xs ih =>
    rw [List.length_cons] at enough
    obtain ⟨n,rfl⟩ : ∃ n, fuel = n+2 := ⟨fuel-2,by omega⟩
    rw [List.flatMap_cons,List.append_assoc,chain_step]
    have width : (chainSteps op).length ≤ 2 := by cases op <;> simp [chainSteps]
    exact ih _ _ _ (by omega)

theorem chain_code (p : Program) (x y : Bits) (t : List Bits) (path : Machine.Chain.Path) :
    (execute p 512 2000000 (atRegs x y 0 0 0 0 0 0 0 t) (chainCode path)).bind (fun r => r.2.regs[0]?) =
    some (observe (Machine.Chain.result x y path.steps)) := by
  have start (tail : List Step) :
      execute p 512 2000000 (atRegs x y 0 0 0 0 0 0 0 t) (.read 0 0 :: tail) =
      execute p 512 1999999 (atRegs x y 0 0 x 0 0 0 0 t) tail := by
    rw [execute,execute]
    simp only [List.forIn_cons]
    rfl
  have bound := path.bound
  rw [chainCode,start,← Machine.Chain.run_reverse,← finish_eq]
  exact chain_run p x y x 0 t _ _ (by rw [List.length_reverse]; omega)

theorem formula_code (p : Program) (x y : Bits) (plan : Machine.Formula.Plan) :
    (execute p 512 2000000 (Formula.state x y (Array.replicate 256 0))
      (Formula.emitAt 0 plan.tree ++ publish)).bind (fun r => r.2.regs[0]?) =
    some (observe (Machine.Formula.value x y plan.tree)) := by
  have size := plan.size
  obtain ⟨n,h⟩ : ∃ n, 2000000 = n+7+Machine.Formula.cost plan.tree :=
    ⟨1999993-Machine.Formula.cost plan.tree,by omega⟩
  obtain ⟨⟨regs⟩,sz,keep,out,ran⟩ := Formula.registers p x y plan.tree 0 (Array.replicate 256 0)
    (by rw [Array.size_replicate]; omega) publish (n+7)
  rw [h,ran,← finish_eq]
  rw [Array.size_replicate] at sz
  change regs.length = 256 at sz
  rcases regs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,regs⟩⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at sz
  all_goals try omega
  change some a = _ at out
  rw [← Option.some.inj out]
  exact publish_ok p n x y 0 0 a b c d e regs

theorem registers (p : Program) (op : Op) (x y : Bits) :
    (execute p 512 2000000 (frame (method op) [x,y]) (method op).code).bind (fun r => r.2.regs[0]?) =
    some (observe (eval op x y)) := by
  rw [initial]
  cases op
  case formula plan => exact formula_code p x y plan
  case chain path => exact chain_code p x y _ path
  case minimum =>
    refine (select_ok p x y _ true).trans ?_
    rw [finish_eq,pick_eq,Machine.Extrema.observed]; rfl
  case maximum =>
    refine (select_ok p x y _ false).trans ?_
    rw [finish_eq,pick_eq,Machine.Extrema.observed]; rfl
  all_goals
    rw [← finish_eq]
    exact compute p x y _ _ _ rfl

theorem run_ok {p : Program} {op : Op} (entry : p.methods[p.entry]? = some (method op)) (x y : Bits) :
    run p [x.toNat,y.toNat] = some (observe (eval op x y)) := by
  have args : (method op).args = [0x7c,0x7c] := rfl
  simp [run,entry,args,guard,x.isLt,y.isLt,bits]
  exact registers p op x y


deriving instance DecidableEq for Alu

-- Calls and branches cannot match any of these entry points.
def sameStep : Step → Step → Bool
  | .literal i a,.literal j b => i == j && decide (a = b)
  | .read i a,.read j b | .write i a,.write j b => i == j && a == b
  | .compute a i,.compute b j => i == j && decide (a = b)
  | _,_ => false

theorem sameStep_sound {a b : Step} (h : sameStep a b) : a = b := by
  cases a <;> cases b <;> simp_all [sameStep]

def sameSteps : List Step → List Step → Bool
  | [],[] => true
  | a::xs,b::ys => sameStep a b && sameSteps xs ys
  | _,_ => false

theorem sameSteps_sound {xs ys : List Step} (h : sameSteps xs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [sameSteps]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      rw [sameStep_sound a,ih b]

def accepts (p : Program) (op : Op) : Bool :=
  match p.methods[p.entry]? with
  | none => false
  | some f => f.args == (method op).args && f.locals == (method op).locals &&
      sameSteps f.code (method op).code

theorem accepts_sound {p : Program} {op : Op} (gate : accepts p op) :
    p.methods[p.entry]? = some (method op) := by
  unfold accepts at gate
  split at gate
  · contradiction
  rename_i f h
  rcases f with ⟨args,locals,code⟩
  simp only [Bool.and_eq_true,beq_iff_eq] at gate
  obtain ⟨⟨ha,hl⟩,hc⟩ := gate
  rw [h,ha,hl,sameSteps_sound hc]

def check (sources : List String) (name : String) (wasm image : WasmBytes.Data) : Bool :=
  match schedule name wasm with
  | none => false
  | some p => file name p == some image && checkWith (accepts p) sources name wasm

theorem lanes {name : String} {wasm image : WasmBytes.Data} {p : Program} {op : Op}
    (plan : schedule name wasm = some p) (text : file name p = some image)
    (entry : p.methods[p.entry]? = some (method op)) (count : Nat) (data old : Nat → Bits) :
    laneResult name wasm image count data old = fun i => some (if i < count then
      observe (eval op (data i) (data (count+i))) else old i) := by
  funext i
  by_cases active : i < count
  · have inputs : column data count i (method op).args.length =
        [(data i).toNat,(data (count+i)).toNat] := by
      change ([0,1] : List Nat).map (fun j => (data (count*j + i)).toNat) = _
      simp
    simp [laneResult,active,Nat.not_le.mpr active,plan,text,guard,entry,inputs,run_ok entry]
  · simp [laneResult,active,Nat.le_of_not_lt active]

theorem sound {sources : List String} {name : String} {wasm image : WasmBytes.Data}
    (ok : check sources name wasm image) :
    ∃ book id f op p, read sources [] = .ok book ∧ book.defs[id]? = some f ∧
      f.decl.name = name ∧ f.decl.ret = 64 ∧ Web.image book name id = some wasm ∧
      (∃ a b, f.decl.args = [(a,64),(b,64)] ∧ a ≠ b ∧ f.body = .ret (expression op a b)) ∧
      schedule name wasm = some p ∧ file name p = some image ∧
      (∀ x y : Bits,
        applyMethod book.defs f [x.toNat,y.toNat] = .ok (eval op x y).toNat ∧
        Machine.runModule wasm name [x.toNat,y.toNat] = some (.double (observe (eval op x y))) ∧
        run p [x.toNat,y.toNat] = some (observe (eval op x y))) ∧
      ∀ count data old, laneResult name wasm image count data old = fun i => some
        (if i < count then observe (eval op (data i) (data (count+i))) else old i) := by
  unfold check at ok
  split at ok
  · contradiction
  rename_i p plan
  obtain ⟨text,accepted⟩ := Bool.and_eq_true_iff.mp ok
  have artifact := beq_iff_eq.mp text
  obtain ⟨book,id,f,op,gate,source,root,named,ret,bytes,body,both⟩ := sound_with accepted
  have entry := accepts_sound gate
  exact ⟨book,id,f,op,p,source,root,named,ret,bytes,body,plan,artifact,
    fun x y => ⟨(both x y).1,(both x y).2,run_ok entry x y⟩,lanes plan artifact entry⟩

#print axioms sound
end Sator.FloatSource.Gpu.Primitive
