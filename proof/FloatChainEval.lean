import FloatChain

namespace Sator.FloatSource.Machine.Chain
open Binary64

theorem expr_ty (a b : String) (xs : List Action) : (expr a b xs).ty = 64 := by
  cases xs with
  | nil => rfl
  | cons h _ => cases h <;> rfl

def env (a b : String) (x y : Bits) : Env := [(a,x.toNat),(b,y.toNat)]

theorem arg_run (call : Invoke) (d n : Nat) (a b : String) (x y : Bits) (r : Arg)
    (ne : a ≠ b) :
    (evaluate call (d+1) (env a b x y) (r.term a b)).run (n+1) =
      .ok ((r.value x y).toNat,n) := by
  have ha : (env a b x y).lookup a = some x.toNat := by simp [env]
  have hb : (env a b x y).lookup b = some y.toNat := by
    rw [env,List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm ne)]
    simp
  cases r <;> simp only [Arg.term,evaluate,ha,hb] <;> rfl

theorem tick_ok (n : Nat) : tick.run (n+1) = .ok ((),n) := by rfl

theorem bound_ok {α β : Type} {s t : Nat} {x : Eval α} {v : α}
    (h : x.run s = .ok (v,t)) (k : α → Eval β) :
    (x >>= k).run s = (k v).run t := by
  rw [StateT.run_bind,h]
  rfl

def single (call : Invoke) (d : Nat) (e : Env) (t : Term) (op : String) : Eval Nat := do
  tick
  let some v := builtin op t.ty (← [t].mapM (evaluate call d e)) |
    throw "unsupported binary64 builtin"
  return v

theorem single_abs (call : Invoke) (d : Nat) (e : Env) (t : Term) :
    evaluate call (d+1) e (.apply 64 "abs" [t]) = single call d e t "abs" := by
  rw [evaluate]; rfl

theorem single_sqrt (call : Invoke) (d : Nat) (e : Env) (t : Term) :
    evaluate call (d+1) e (.apply 64 "sqrt" [t]) = single call d e t "sqrt" := by
  rw [evaluate]; rfl

theorem operation (call : Invoke) (d n m : Nat) (a b : String) (x y z : Bits)
    (ne : a ≠ b) (t : Term) (ty : t.ty = 64)
    (run : (evaluate call (d+1) (env a b x y) t).run n = .ok (z.toNat,m+1))
    (h : Action) :
    ∃ k, m ≤ k ∧ (evaluate call (d+2) (env a b x y) (wrap a b h t)).run (n+1) =
      .ok ((action x y h z).toNat,k) := by
  have hz : bits z.toNat = z := by simp [bits]
  cases h with
  | binary op r =>
    refine ⟨m,Nat.le_refl _,?_⟩
    have hr : bits (r.value x y).toNat = r.value x y := by simp [bits]
    have notAnd : (op.symbol == "&&") = false := by cases op <;> rfl
    have notOr : (op.symbol == "||") = false := by cases op <;> rfl
    rw [wrap,evaluate,bound_ok (tick_ok n),bound_ok run]
    simp only [notAnd,notOr,Bool.false_and,Bool.false_eq_true,ite_false,
      bound_ok (arg_run call d m a b x y r ne),ty,beq_self_eq_true,ite_true,hz,hr]
    cases op <;> rfl
  | neg =>
    refine ⟨m+1,Nat.le_succ _,?_⟩
    rw [wrap,evaluate,bound_ok (tick_ok n),bound_ok run,hz]
    rfl
  | abs | sqrt =>
    refine ⟨m+1,Nat.le_succ _,?_⟩
    have args : ([t].mapM (evaluate call (d+1) (env a b x y))).run n =
        .ok ([z.toNat],m+1) := by
      rw [List.mapM_cons,bound_ok run]; rfl
    rw [wrap]
    first | rw [single_abs] | rw [single_sqrt]
    unfold single
    rw [bound_ok (tick_ok n),bound_ok args,ty]
    simp only [builtin,hz]
    rfl

theorem chain_run (call : Invoke) (a b : String) (ne : a ≠ b) (x y : Bits)
    (steps : List Action) (d n : Nat) (depth : steps.length < d) (fuel : steps.length*2 < n) :
    ∃ k, n ≤ k + steps.length*2 + 1 ∧
      (evaluate call d (env a b x y) (expr a b steps)).run n =
        .ok ((result x y steps).toNat,k) := by
  induction steps generalizing d n with
  | nil =>
    cases d with
    | zero => omega
    | succ d =>
      cases n with
      | zero => omega
      | succ n => exact ⟨n,by simp,arg_run call d n a b x y .first ne⟩
  | cons h steps ih =>
    rw [List.length_cons] at depth fuel ⊢
    obtain ⟨d,rfl⟩ : ∃ m,d = m+2 := ⟨d-2,by omega⟩
    obtain ⟨n,rfl⟩ : ∃ m,n = m+1 := ⟨n-1,by omega⟩
    obtain ⟨k,left,seen⟩ := ih (d+1) n (by omega) (by omega)
    obtain ⟨k,rfl⟩ : ∃ m,k = m+1 := ⟨k-1,by omega⟩
    obtain ⟨remaining,lower,done⟩ := operation call d n k a b x y _ ne _ (expr_ty _ _ _) seen h
    exact ⟨remaining,by omega,done⟩

theorem source_run (fs : List Function) (f : Function) (p : Path) (a b : String)
    (params : f.decl.args = [(a,64),(b,64)]) (body : f.body = .ret (expr a b p.steps))
    (ne : a ≠ b) (x y : Bits) :
    applyMethod fs f [x.toNat,y.toNat] = .ok (result x y p.steps).toNat := by
  have bound := p.bound
  obtain ⟨k,_,executed⟩ := chain_run (invoke fs 128) a b ne x y p.steps 128 100000 (by omega) (by omega)
  unfold applyMethod
  rw [body,params]
  change (evaluate (invoke fs 128) 128 (env a b x y) (expr a b p.steps)).run' 100000 = _
  unfold StateT.run at executed
  rw [StateT.run',executed]
  rfl

#print axioms source_run
end Sator.FloatSource.Machine.Chain
