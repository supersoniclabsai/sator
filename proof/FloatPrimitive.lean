import FloatExtrema

/-! Universal agreement for a direct binary64 arithmetic entry.
    Match both the independently read expression and the actual decoded
    machine instructions. The two executions include all bit patterns,
    with NaN normalization at the observable return boundary. -/
namespace Sator.FloatSource.Machine.Primitive
open Binary64

inductive Op where
  | add | sub | mul | div | minimum | maximum
  deriving DecidableEq

def symbol : Op → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .minimum => "min"
  | .maximum => "max"

def eval : Op → Bits → Bits → Bits
  | .add => Soft64.add
  | .sub => Soft64.sub
  | .mul => Soft64.mul
  | .div => Soft64.div
  | .minimum => Soft64.minimum
  | .maximum => Soft64.maximum

def selector : Op → Bool
  | .minimum | .maximum => true
  | _ => false

def expression (op : Op) (a b : String) : Term :=
  if selector op then .apply 64 (symbol op) [.var 64 a,.var 64 b]
  else .binary 64 (symbol op) (.var 64 a) (.var 64 b)

def pairResult (name : String) (args : Eval (List Nat)) : Eval Nat := do
  tick
  let some n := builtin name 64 (← args) | throw "unsupported binary64 builtin"
  return n

theorem read_pair (call : Invoke) (env : Env) (a b : String) (x y : Nat)
    (ha : env.lookup a = some x) (hb : env.lookup b = some y) :
    [Term.var 64 a,.var 64 b].mapM (evaluate call 127 env) =
      (do tick; tick; pure [x,y] : Eval (List Nat)) := by
  have va : evaluate call 127 env (.var 64 a) = (do tick; pure x : Eval Nat) := by
    rw [evaluate]
    simp only [ha]
  have vb : evaluate call 127 env (.var 64 b) = (do tick; pure y : Eval Nat) := by
    rw [evaluate]
    simp only [hb]
  rw [List.mapM_cons,List.mapM_cons,List.mapM_nil,va,vb]
  simp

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
  refine Eq.trans (b := Except.ok (eval op (bits x.toNat) (bits y.toNat)).toNat) ?_ ?_
  · cases op <;> simp only [List.map_cons,List.map_nil,List.zip_cons_cons,List.zip_nil_left,
      FloatSource.execute,expression,selector,symbol,Bool.false_eq_true,ite_true,ite_false]
    case minimum =>
      change (pairResult "min" ([Term.var 64 a,.var 64 b].mapM
        (evaluate (invoke fs 128) 127 [(a,x.toNat),(b,y.toNat)]))).run' 100000 = _
      rw [read_pair _ _ _ _ _ _ getA getB]
      rfl
    case maximum =>
      change (pairResult "max" ([Term.var 64 a,.var 64 b].mapM
        (evaluate (invoke fs 128) 127 [(a,x.toNat),(b,y.toNat)]))).run' 100000 = _
      rw [read_pair _ _ _ _ _ _ getA getB]
      rfl
    all_goals simp only [evaluate,getA,getB]; rfl
  · simp [bits]

def finish (z : Bits) : Value :=
  if ((if Soft64.equal z z then 1 else 0 : BitVec 32) == 0) then .double canonical else .double z

theorem finish_ok (z : Bits) : finish z = .double (observe z) := by
  cases h : isNaN z <;> simp [finish,observe,Soft64.equal,h]

def arithmetic (op : Nat) : List Ins :=
  [.read 0,.read 1,.op op,.write 2,.read 2,.literal (.double canonical),.read 2,.read 2,.op 0x61,.op 0x1b]

def code : Op → List Ins
  | .add => arithmetic 0xa0
  | .sub => arithmetic 0xa1
  | .mul => arithmetic 0xa2
  | .div => arithmetic 0xa3
  | .minimum => Extrema.selectCode true ++ Extrema.publish
  | .maximum => Extrema.selectCode false ++ Extrema.publish

def slots : List Value := Extrema.slots

set_option maxHeartbeats 800000 in
theorem machine_run (fs : Array Func) (op : Op) (x y : Bits) :
    (execute fs 512 2000000 (Value.double x :: Value.double y :: slots).toArray (code op)).map
      (fun p => p.2.2) = some [.double (observe (eval op x y))] := by
  cases op
  case minimum => exact Extrema.run fs true x y
  case maximum => exact Extrema.run fs false x y
  all_goals rw [← finish_ok]; rfl

theorem input_ok (x : Bits) : input 0x7c x.toNat = some (.double x) := by
  simp [input,x.isLt,bits,guard]

def method (op : Op) : Func := ⟨[0x7c,0x7c],0x7c,slots,code op⟩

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
    a != b && p == a && q == b && s == symbol op && f.decl.ret == 64 && selector op == false
  | [(a,64),(b,64)], .ret (.apply 64 s [.var 64 p,.var 64 q]) =>
    a != b && p == a && q == b && s == symbol op && f.decl.ret == 64 && selector op == true
  | _,_ => false

theorem source_sound {op : Op} {f : Function} (h : sourceGate op f) :
    f.decl.ret = 64 ∧ ∃ a b, f.decl.args = [(a,64),(b,64)] ∧ a ≠ b ∧
      f.body = .ret (expression op a b) := by
  unfold sourceGate at h
  split at h
  all_goals try contradiction
  all_goals
    rename_i a b s p q args body
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨ne,rfl⟩,rfl⟩,rfl⟩,ret⟩,shape⟩ := h
    refine ⟨ret,_,_,args,ne,?_⟩
    simp [body,expression,shape]

-- Compare only straight-line instructions. Reject calls and branches.
def sameIns : Ins → Ins → Bool
  | .read a,.read b | .write a,.write b | .op a,.op b => a == b
  | .literal a,.literal b => decide (a = b)
  | _,_ => false

theorem sameIns_sound {a b : Ins} (h : sameIns a b) : a = b := by
  cases a <;> cases b <;> simp_all [sameIns]

def sameCode : List Ins → List Ins → Bool
  | [],[] => true
  | a::xs,b::ys => sameIns a b && sameCode xs ys
  | _,_ => false

theorem sameCode_sound {xs ys : List Ins} (h : sameCode xs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [sameCode]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      rw [sameIns_sound a,ih b]

def machineGate (op : Op) (f : Func) : Bool :=
  f.args == [0x7c,0x7c] && f.ret == 0x7c && decide (f.locals = slots) && sameCode f.instructions (code op)

theorem machine_sound {op : Op} {f : Func} (h : machineGate op f) : f = method op := by
  rcases f with ⟨args,ret,ls,ins⟩
  simp only [machineGate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hr⟩,hl⟩,body⟩ := h
  rw [ha,hr,hl,sameCode_sound body]
  rfl

/-- No contract or observation can stand in for the all-input translation.
    The selected entry has exactly two F64 parameters, in operand order. -/
def checkWith (accept : Op → Bool) (sources : List String) (name : String) (file : WasmBytes.Data) : Bool :=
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
        [Op.add,.sub,.mul,.div,.minimum,.maximum].any (fun op => sourceGate op f && machineGate op g && accept op)
    | _,_ => false

theorem sound_with {accept : Op → Bool} {sources : List String} {name : String} {file : WasmBytes.Data}
    (ok : checkWith accept sources name file) :
    ∃ p id f op, accept op ∧ read sources [] = .ok p ∧ p.defs[id]? = some f ∧ f.decl.name = name ∧
      f.decl.ret = 64 ∧ Web.image p name id = some file ∧
      (∃ a b, f.decl.args = [(a,64),(b,64)] ∧ a ≠ b ∧ f.body = .ret (expression op a b)) ∧
      ∀ x y : Bits,
        applyMethod p.defs f [x.toNat,y.toNat] = .ok (eval op x y).toNat ∧
        runModule file name [x.toNat,y.toNat] = some (.double (observe (eval op x y))) := by
  unfold checkWith at ok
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
  obtain ⟨⟨named,image⟩,op,_,⟨src,machine⟩,extra⟩ := ok
  obtain ⟨ret,a,b,params,ne,body⟩ := source_sound src
  rw [machine_sound machine] at chosen
  exact ⟨p,_,f,op,extra,source,entry,named,ret,image,⟨a,b,params,ne,body⟩,fun x y =>
    ⟨source_run _ _ _ _ _ params body ne x y,file_run decoded chosen x y⟩⟩

def check := checkWith (fun _ => true)

theorem sound {sources : List String} {name : String} {file : WasmBytes.Data}
    (ok : check sources name file) :
    ∃ p id f op, read sources [] = .ok p ∧ p.defs[id]? = some f ∧ f.decl.name = name ∧
      f.decl.ret = 64 ∧ Web.image p name id = some file ∧
      (∃ a b, f.decl.args = [(a,64),(b,64)] ∧ a ≠ b ∧ f.body = .ret (expression op a b)) ∧
      ∀ x y : Bits,
        applyMethod p.defs f [x.toNat,y.toNat] = .ok (eval op x y).toNat ∧
        runModule file name [x.toNat,y.toNat] = some (.double (observe (eval op x y))) := by
  obtain ⟨p,id,f,op,_,h⟩ := sound_with ok
  exact ⟨p,id,f,op,h⟩

#print axioms sound_with
#print axioms sound
end Sator.FloatSource.Machine.Primitive
