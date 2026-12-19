import FloatFormulaWasm

/-! Universal agreement for a binary64 arithmetic entry.
    Match both the independently read expression and the actual decoded
    machine instructions. The two executions include all bit patterns,
    with NaN normalization at the observable return boundary. -/
namespace Sator.FloatSource.Machine.Primitive
open Binary64

inductive Op where
  | add | sub | mul | div | minimum | maximum
  | chain (path : Chain.Path)
  | formula (p : Formula.Plan)
  deriving DecidableEq

def symbol : Op → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .minimum => "min"
  | .maximum => "max"
  | .chain _ | .formula _ => ""

def eval : Op → Bits → Bits → Bits
  | .add => Soft64.add
  | .sub => Soft64.sub
  | .mul => Soft64.mul
  | .div => Soft64.div
  | .minimum => Soft64.minimum
  | .maximum => Soft64.maximum
  | .formula p => fun x y => Formula.value x y p.tree
  | .chain p => fun x y => Chain.result x y p.steps

def selector : Op → Bool
  | .minimum | .maximum => true
  | _ => false

def expression (op : Op) (a b : String) : Term :=
  match op with
  | .formula p => Formula.term a b p.tree
  | .chain p => Chain.expr a b p.steps
  | _ => if selector op then .apply 64 (symbol op) [.var 64 a,.var 64 b]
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
  have tree (p : Formula.Plan) (eq : op = .formula p) :
      applyMethod fs f [x.toNat,y.toNat] = .ok (eval op (bits x.toNat) (bits y.toNat)).toNat := by
    subst op
    simp only [bits,BitVec.ofNat_toNat]
    exact Formula.source_run fs f p a b params body distinct x y
  have nested (p : Chain.Path) (eq : op = .chain p) :
      applyMethod fs f [x.toNat,y.toNat] = .ok (eval op (bits x.toNat) (bits y.toNat)).toNat := by
    subst op
    simp only [bits,BitVec.ofNat_toNat]
    exact Chain.source_run fs f p a b params body distinct x y
  unfold applyMethod
  rw [params,body]
  have getA : ([(a,x.toNat),(b,y.toNat)] : Env).lookup a = some x.toNat := by simp
  have getB : ([(a,x.toNat),(b,y.toNat)] : Env).lookup b = some y.toNat := by
    rw [List.lookup_cons, show (b == a) = false from beq_eq_false_iff_ne.mpr (Ne.symm distinct)]
    simp
  refine Eq.trans (b := Except.ok (eval op (bits x.toNat) (bits y.toNat)).toNat) ?_ ?_
  · cases op <;> simp only [List.map_cons,List.map_nil,List.zip_cons_cons,List.zip_nil_left,
      FloatSource.execute,expression,selector,symbol,Bool.false_eq_true,ite_true,ite_false]
    case formula p =>
      have h := tree p rfl
      simpa only [applyMethod,params,body,expression,List.map_cons,List.map_nil,List.zip_cons_cons,
        List.zip_nil_left,FloatSource.execute] using h
    case chain p =>
      have h := nested p rfl
      simpa only [applyMethod,params,body,expression,List.map_cons,List.map_nil,List.zip_cons_cons,
        List.zip_nil_left,FloatSource.execute] using h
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
  | .formula p => Formula.code p
  | .chain p => Chain.code p

def slots : List Value := Extrema.slots

set_option maxHeartbeats 800000 in
theorem machine_run (fs : Array Func) (op : Op) (x y : Bits) :
    (execute fs 512 2000000 (Value.double x :: Value.double y :: slots).toArray (code op)).map
      (fun p => p.2.2) = some [.double (observe (eval op x y))] := by
  cases op
  case minimum => exact Extrema.run fs true x y
  case maximum => exact Extrema.run fs false x y
  case formula p => exact Formula.code_ok fs x y p
  case chain p => exact Chain.code_ok fs x y p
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

def candidates (a b : String) (t : Term) : List Op :=
  match t with
  | .binary 64 s (.var 64 x) (.var 64 y) =>
    if x == a && y == b then [Op.add,.sub,.mul,.div].filter (fun o => symbol o == s)
    else ((Chain.recognize a b t).map Op.chain).toList
  | .apply 64 "min" [.var 64 x,.var 64 y] => if x == a && y == b then [.minimum] else []
  | .apply 64 "max" [.var 64 x,.var 64 y] => if x == a && y == b then [.maximum] else []
  | _ => ((Chain.recognize a b t).map Op.chain).toList

theorem parsed_chain {a b : String} {t : Term} {op : Op}
    (h : op ∈ ((Chain.recognize a b t).map Op.chain).toList) : t = expression op a b := by
  cases parsed : Chain.recognize a b t with
  | none => simp [parsed] at h
  | some p =>
    simp [parsed] at h
    subst op
    exact Chain.recognize_sound parsed

theorem reconstructed {a b : String} {t : Term} {op : Op}
    (h : op ∈ candidates a b t) : t = expression op a b := by
  unfold candidates at h
  split at h
  · split at h
    · rename_i same
      simp only [Bool.and_eq_true,beq_iff_eq] at same
      obtain ⟨valid,eq⟩ := List.mem_filter.mp h
      rw [same.1,same.2,← beq_iff_eq.mp eq]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
      rcases valid with rfl|rfl|rfl|rfl <;> rfl
    exact parsed_chain h
  · split at h
    · rename_i same
      simp only [Bool.and_eq_true,beq_iff_eq] at same
      simp only [List.mem_singleton] at h
      rw [same.1,same.2,h]; rfl
    contradiction
  · split at h
    · rename_i same
      simp only [Bool.and_eq_true,beq_iff_eq] at same
      simp only [List.mem_singleton] at h
      rw [same.1,same.2,h]; rfl
    contradiction
  · exact parsed_chain h

def arithmeticCandidates (a b : String) (t : Term) : List Op :=
  match candidates a b t with
  | [] => ((Formula.recognize a b t).map Op.formula).toList
  | xs => xs

theorem arithmetic_sound {a b : String} {t : Term} {op : Op}
    (h : op ∈ arithmeticCandidates a b t) : t = expression op a b := by
  unfold arithmeticCandidates at h
  split at h
  · cases parsed : Formula.recognize a b t with
    | none => simp [parsed] at h
    | some p =>
      simp [parsed] at h
      subst op
      exact Formula.recognize_sound parsed
  · exact reconstructed h

def operations (f : Function) : List Op :=
  match f.decl.args,f.body with
  | [(a,64),(b,64)],.ret t =>
    if a != b && f.decl.ret == 64 then arithmeticCandidates a b t else []
  | _,_ => []

/-- Without a caller-supplied reference, retain the chain profile. -/
def chainEntry (sources : List String) (name : String) : Bool :=
  match read sources [] with
  | .error _ => false
  | .ok p =>
    match p.defs.find? (·.decl.name == name) with
    | none => false
    | some f => (operations f).any fun op => match op with
      | .formula _ => false
      | _ => true

def sourceGate (op : Op) (f : Function) : Bool := decide (op ∈ operations f)

theorem source_sound {op : Op} {f : Function} (h : sourceGate op f) :
    f.decl.ret = 64 ∧ ∃ a b, f.decl.args = [(a,64),(b,64)] ∧ a ≠ b ∧
      f.body = .ret (expression op a b) := by
  have ok : op ∈ operations f := of_decide_eq_true h
  unfold operations at ok
  split at ok
  · rename_i a b t args body
    split at ok
    · rename_i valid
      simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at valid
      exact ⟨valid.2,a,b,args,valid.1,body.trans (congrArg Tree.ret (arithmetic_sound ok))⟩
    contradiction
  contradiction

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
    The selected entry has two F64 parameters and a closed arithmetic body. -/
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
        (operations f).any (fun op => machineGate op g && accept op)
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
  obtain ⟨⟨named,image⟩,op,src,machine,extra⟩ := ok
  obtain ⟨ret,a,b,params,ne,body⟩ := source_sound (op := op) (f := f) (decide_eq_true src)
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
