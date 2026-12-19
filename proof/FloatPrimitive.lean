import FloatMachine

/-! Universal agreement for a direct binary64 arithmetic entry.
    Match both the independently read expression and the actual decoded
    machine instructions. The two executions include all bit patterns,
    with NaN normalization at the observable return boundary. -/
namespace Sator.FloatSource.Machine.Primitive
open Binary64

inductive Op where
  | add | sub | mul | div
  deriving DecidableEq

def symbol : Op → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"

def eval : Op → Bits → Bits → Bits
  | .add => Soft64.add
  | .sub => Soft64.sub
  | .mul => Soft64.mul
  | .div => Soft64.div

def expression (op : Op) (a b : String) : Term :=
  .binary 64 (symbol op) (.var 64 a) (.var 64 b)

theorem source_run (fs : List Function) (f : Function) (op : Op) (a b : String)
    (params : f.decl.args = [(a,64),(b,64)]) (body : f.body = .ret (expression op a b))
    (distinct : a ≠ b) (x y : Bits) :
    applyMethod fs f [x.toNat,y.toNat] = .ok (eval op x y).toNat := by
  unfold applyMethod
  rw [params,body]
  have getA : ([(a,x.toNat),(b,y.toNat)] : Env).lookup a = some x.toNat := by simp
  have getB : ([(a,x.toNat),(b,y.toNat)] : Env).lookup b = some y.toNat := by
    rw [List.lookup_cons, show (b == a) = false from beq_eq_false_iff_ne.mpr (Ne.symm distinct)]
    simp
  simp only [List.map_cons,List.map_nil,List.zip_cons_cons,List.zip_nil_left, FloatSource.execute,
    expression, evaluate, getA, getB]
  refine Eq.trans (b := Except.ok (eval op (bits x.toNat) (bits y.toNat)).toNat) ?_ ?_
  · cases op <;> rfl
  · simp [bits]

def opcode : Op → Nat
  | .add => 0xa0
  | .sub => 0xa1
  | .mul => 0xa2
  | .div => 0xa3

def finish (z : Bits) : Value :=
  if ((if Soft64.equal z z then 1 else 0 : BitVec 32) == 0) then .double canonical else .double z

theorem finish_ok (z : Bits) : finish z = .double (observe z) := by
  cases h : isNaN z <;> simp [finish,observe,Soft64.equal,h]

def code (op : Nat) : List Ins :=
  [.read 0,.read 1,.op op,.write 2,.read 2,.literal (.double canonical),.read 2,.read 2,.op 0x61,.op 0x1b]

def slots : List Value := [.double 0,.double 0,.word 0,.word 0]

set_option maxHeartbeats 800000 in
theorem machine_run (fs : Array Func) (op : Op) (x y : Bits) :
    (execute fs 512 2000000 (Value.double x :: Value.double y :: slots).toArray (code (opcode op))).map
      (fun p => p.2.2) = some [.double (observe (eval op x y))] := by
  rw [← finish_ok]
  cases op <;> rfl

theorem input_ok (x : Bits) : input 0x7c x.toNat = some (.double x) := by
  simp [input,x.isLt,bits,guard]

def method (op : Op) : Func := ⟨[0x7c,0x7c],0x7c,slots,code (opcode op)⟩

theorem file_run {file : WasmBytes.Data} {name : String} {m : Module} {op : Op}
    (decoded : decodeModule name file = some m) (chosen : m.functions[m.entry]? = some (method op))
    (x y : Bits) :
    runModule file name [x.toNat,y.toNat] = some (.double (observe (eval op x y))) := by
  obtain ⟨⟨n,ls,stack⟩,ran,eq⟩ := Option.map_eq_some_iff.mp (machine_run m.functions op x y)
  change stack = _ at eq
  subst stack
  simp [runModule,decoded,chosen,method,input_ok,ran,Value.ty,guard]

def sourceGate (op : Op) (f : Function) : Bool :=
  match f.decl.args, f.body with
  | [(a,64),(b,64)], .ret (.binary 64 s (.var 64 p) (.var 64 q)) =>
    a != b && p == a && q == b && s == symbol op && f.decl.ret == 64
  | _,_ => false

theorem source_sound {op : Op} {f : Function} (h : sourceGate op f) :
    f.decl.ret = 64 ∧ ∃ a b, f.decl.args = [(a,64),(b,64)] ∧ a ≠ b ∧
      f.body = .ret (expression op a b) := by
  unfold sourceGate at h
  split at h
  · rename_i a b s p q args body
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨ne,rfl⟩,rfl⟩,rfl⟩,ret⟩ := h
    exact ⟨ret,_,_,args,ne,body⟩
  · contradiction

def machineGate (op : Op) (f : Func) : Bool :=
  match f.instructions with
  | [.read 0,.read 1,.op k,.write 2,.read 2,.literal (.double z),.read 2,.read 2,.op 0x61,.op 0x1b] =>
    k == opcode op && z == canonical && f.args == [0x7c,0x7c] && f.ret == 0x7c && decide (f.locals = slots)
  | _ => false

theorem machine_sound {op : Op} {f : Func} (h : machineGate op f) : f = method op := by
  rcases f with ⟨args,ret,ls,ins⟩
  simp only [machineGate] at h
  split at h
  · rename_i k z
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hk,hz⟩,ha⟩,hr⟩,hl⟩ := h
    rw [ha,hr,hl,hk,hz]
    rfl
  · contradiction

/-- No contract or observation can stand in for the all-input translation.
    The selected entry has exactly two F64 parameters, in operand order. -/
def check (sources : List String) (name : String) (file : WasmBytes.Data) : Bool :=
  match read sources [] with
  | .error _ => false
  | .ok p =>
    let id := p.defs.findIdx (·.decl.name == name)
    match p.defs[id]?, decodeModule name file with
    | some f, some m =>
      match m.functions[m.entry]? with
      | none => false
      | some g =>
        f.decl.name == name && Web.image p name id == some file &&
        [Op.add,.sub,.mul,.div].any (fun op => sourceGate op f && machineGate op g)
    | _,_ => false

theorem sound {sources : List String} {name : String} {file : WasmBytes.Data}
    (ok : check sources name file) :
    ∃ p id f op, read sources [] = .ok p ∧ p.defs[id]? = some f ∧ f.decl.name = name ∧
      f.decl.ret = 64 ∧ Web.image p name id = some file ∧
      (∃ a b, f.decl.args = [(a,64),(b,64)] ∧ a ≠ b ∧ f.body = .ret (expression op a b)) ∧
      ∀ x y : Bits,
        applyMethod p.defs f [x.toNat,y.toNat] = .ok (eval op x y).toNat ∧
        runModule file name [x.toNat,y.toNat] = some (.double (observe (eval op x y))) := by
  unfold check at ok
  split at ok
  · contradiction
  rename_i p source
  dsimp only at ok
  split at ok
  all_goals try contradiction
  rename_i f m entry decoded
  split at ok
  · contradiction
  rename_i g chosen
  simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at ok
  obtain ⟨⟨named,image⟩,op,_,src,machine⟩ := ok
  obtain ⟨ret,a,b,params,ne,body⟩ := source_sound src
  rw [machine_sound machine] at chosen
  exact ⟨p,_,f,op,source,entry,named,ret,image,⟨a,b,params,ne,body⟩,fun x y =>
    ⟨source_run _ _ _ _ _ params body ne x y,file_run decoded chosen x y⟩⟩

#print axioms sound
end Sator.FloatSource.Machine.Primitive
