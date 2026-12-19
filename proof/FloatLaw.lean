import FloatPrimitive

/-! Exact observable F64 contracts. Compare both U32 words of the
    published result. This distinguishes signed zeros and permits NaNs
    without assuming reflexivity of floating-point equality. -/
namespace Sator.FloatSource.ExactLaw
open Binary64 Machine.Primitive Machine.Chain

def word (op name : String) : Term := .apply 32 op [.var 64 name]

def pair (op actual expected : String) : Term :=
  .binary 0 "==" (word op actual) (word op expected)

def comparison (actual expected : String) : Term :=
  .binary 0 "&&" (pair "bits_lo" actual expected) (pair "bits_hi" actual expected)

def invokePair (id : Nat) (a b : String) : Term :=
  .call 64 id [.var 64 a,.var 64 b]

def body (id : Nat) (op : Op) (a b expected actual : String) : Tree :=
  .bind expected (expression op a b)
    (.bind actual (invokePair id a b) (.ret (comparison actual expected)))

/-- Include both the operand budget of the interpreter and the work
    remaining for the second evaluation in a contract. -/
theorem expression_run (call : Invoke) (op : Op) (a b : String) (ne : a ≠ b)
    (x y : Bits) (n : Nat) (room : 241 ≤ n) :
    ∃ k, n ≤ k+241 ∧ (evaluate call 128 (env a b x y) (expression op a b)).run n =
      .ok ((eval op x y).toNat,k) := by
  suffices h : ∃ k, n ≤ k+241 ∧ (evaluate call 128 (env a b x y) (expression op a b)).run n =
      .ok ((eval op (bits x.toNat) (bits y.toNat)).toNat,k) by
    simpa [bits] using h
  cases op
  case chain p =>
    have := p.bound
    obtain ⟨k,lower,done⟩ := chain_run call a b ne x y p.steps 128 n (by omega) (by omega)
    simp only [bits,BitVec.ofNat_toNat]
    exact ⟨k,by omega,done⟩
  case formula p =>
    have := p.bound
    have size := p.size
    have done := Machine.Formula.run call a b ne x y p.tree 128
      (n - Machine.Formula.cost p.tree) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at done
    simp only [bits,BitVec.ofNat_toNat]
    exact ⟨_,by omega,done⟩
  all_goals
    obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
    have ha : (env a b x y).lookup a = some x.toNat := by simp [env]
    have hb : (env a b x y).lookup b = some y.toNat := by
      rw [env,List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm ne)]
      simp
    refine ⟨k,by omega,?_⟩
  case minimum =>
    change (pairResult "min" ([Term.var 64 a,.var 64 b].mapM
      (evaluate call 127 (env a b x y)))).run _ = _
    rw [read_pair _ _ _ _ _ _ ha hb]
    rfl
  case maximum =>
    change (pairResult "max" ([Term.var 64 a,.var 64 b].mapM
      (evaluate call 127 (env a b x y)))).run _ = _
    rw [read_pair _ _ _ _ _ _ ha hb]
    rfl
  all_goals
    simp only [expression,selector,symbol,Bool.false_eq_true,ite_false,evaluate,ha,hb]
    rfl

/-- A contract may call a direct expression or an immutable block.
    Its argument evaluation and comparison share the same work budget. -/
def Realizes (f : Function) (op : Op) (budget : Nat) : Prop :=
  ∃ a b, f.decl.args = [(a,64),(b,64)] ∧
    ∀ (call : Invoke) (x y : Bits) (n : Nat), budget ≤ n →
      ∃ k, n ≤ k + budget ∧ (execute call f.body (env a b x y)).run n =
        .ok ((eval op x y).toNat,k)

theorem realizes_gate {f : Function} {op : Op} (gate : sourceGate op f) :
    Realizes f op 241 := by
  obtain ⟨_,a,b,params,ne,body⟩ := source_sound gate
  refine ⟨a,b,params,?_⟩
  rw [body]
  exact fun call x y n room => expression_run call op a b ne x y n room

theorem call_run {budget : Nat} {fs : List Function} {f : Function} {id : Nat} {op : Op}
    (root : fs[id]? = some f) (gate : Realizes f op budget) (a b : String)
    (x y : Bits) (locals : Env) (ha : locals.lookup a = some x.toNat)
    (hb : locals.lookup b = some y.toNat) (n : Nat) (room : budget + 3 ≤ n) :
    ∃ k, n ≤ k+budget+3 ∧
      (evaluate (invoke fs 128) 128 locals (invokePair id a b)).run n =
        .ok ((eval op x y).toNat,k) := by
  obtain ⟨u,v,params,tree⟩ := gate
  obtain ⟨n,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  obtain ⟨k,h,done⟩ := tree (invoke fs 127) x y n (by omega)
  refine ⟨k,by omega,?_⟩
  have args : ([Term.var 64 a,.var 64 b].mapM (evaluate (invoke fs 128) 127 locals)).run (n+2) =
      .ok ([x.toNat,y.toNat],n) := by
    rw [read_pair _ _ _ _ _ _ ha hb]; rfl
  rw [invokePair,evaluate,bound_ok (tick_ok _),bound_ok args,invoke]
  simp only [root,params,List.map_cons,List.map_nil,List.zip_cons_cons,List.zip_nil_left]
  exact done

theorem word_run (call : Invoke) (locals : Env) (op key : String) (v z n : Nat)
    (get : locals.lookup key = some v) (which : op = "bits_lo" ∨ op = "bits_hi")
    (seen : builtin op 64 [v] = some z) :
    (evaluate call 126 locals (word op key)).run (n+2) = .ok (z,n) := by
  have var : (evaluate call 125 locals (.var 64 key)).run (n+1) = .ok (v,n) := by
    rw [evaluate]; simp only [get]; rfl
  have args : ([Term.var 64 key].mapM (evaluate call 125 locals)).run (n+1) =
      .ok ([v],n) := by
    rw [List.mapM_cons,bound_ok var]; rfl
  have same : evaluate call 126 locals (word op key) =
      single call 125 locals (.var 64 key) op := by
    rcases which with rfl|rfl <;> rw [word,evaluate] <;> rfl
  rw [same,single,bound_ok (tick_ok _),bound_ok args,Term.ty,seen]
  rfl

theorem pair_run (call : Invoke) (locals : Env) (op a b : String) (v z n : Nat)
    (ha : locals.lookup a = some v) (hb : locals.lookup b = some v)
    (which : op = "bits_lo" ∨ op = "bits_hi")
    (seen : builtin op 64 [v] = some z) :
    (evaluate call 127 locals (pair op a b)).run (n+5) = .ok (1,n) := by
  have left := word_run call locals op a v z (n+2) ha which seen
  have right := word_run call locals op b v z n hb which seen
  rw [pair,evaluate,bound_ok (tick_ok _),bound_ok left]
  simp [bound_ok right]
  have eq : wordOp "==" z z = some 1 := by simp [wordOp]
  simp [word,Term.ty,eq]
  rfl

theorem comparison_run (call : Invoke) (locals : Env) (a b : String) (v n : Nat)
    (ha : locals.lookup a = some v) (hb : locals.lookup b = some v) :
    (evaluate call 128 locals (comparison a b)).run (n+11) = .ok (1,n) := by
  have lo := pair_run call locals "bits_lo" a b v (observable 64 v % 2^32) (n+5) ha hb (.inl rfl) rfl
  have hi := pair_run call locals "bits_hi" a b v (observable 64 v / 2^32) n ha hb (.inr rfl) rfl
  rw [comparison,evaluate,bound_ok (tick_ok _),bound_ok lo]
  simp [bound_ok hi]
  rfl

theorem law_run {budget : Nat} {fs : List Function} {f clause : Function} {id : Nat} {op : Op}
    (root : fs[id]? = some f) (gate : Realizes f op budget)
    (room : budget ≤ 50000) (a b expected actual : String)
    (params : clause.decl.args = [(a,64),(b,64)])
    (tree : clause.body = body id op a b expected actual)
    (ne : a ≠ b) (ea : expected ≠ a) (eb : expected ≠ b) (distinct : actual ≠ expected)
    (x y : Bits) : applyMethod fs clause [x.toNat,y.toNat] = .ok 1 := by
  let z := (eval op x y).toNat
  let locals : Env := (expected,z) :: env a b x y
  have ha : locals.lookup a = some x.toNat := by
    simp [List.lookup_cons,locals,env,beq_eq_false_iff_ne.mpr (Ne.symm ea)]
  have hb : locals.lookup b = some y.toNat := by
    simp [List.lookup_cons,locals,env,beq_eq_false_iff_ne.mpr (Ne.symm eb),beq_eq_false_iff_ne.mpr (Ne.symm ne)]
  obtain ⟨m,h1,first⟩ := expression_run (invoke fs 128) op a b ne x y 100000 (by decide)
  obtain ⟨n,h2,second⟩ := call_run root gate a b x y locals ha hb m (by omega)
  obtain ⟨n,rfl⟩ : ∃ k, n = k+11 := ⟨n-11,by omega⟩
  have check := comparison_run (invoke fs 128) ((actual,z)::locals) actual expected z n
    (by simp) (by simp [List.lookup_cons,locals,beq_eq_false_iff_ne.mpr (Ne.symm distinct)])
  have result : (execute (invoke fs 128) clause.body (env a b x y)).run 100000 = .ok (1,n) := by
    rw [tree,body,execute,bound_ok first,execute,bound_ok second,execute]
    exact check
  unfold applyMethod
  rw [params]
  change (execute (invoke fs 128) clause.body (env a b x y)).run' 100000 = _
  unfold StateT.run at result
  rw [StateT.run',result]; rfl

#print axioms law_run
end Sator.FloatSource.ExactLaw
