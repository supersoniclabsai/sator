import FloatFormula

/-! Symbolic execution of immutable F64 locals. A local read consumes one
    evaluator step even when its defining expression is used many times.
    Bound the expanded expression at each assignment, before reusing it. -/
namespace Sator.FloatSource.Bindings
open Binary64 Machine.Formula Machine.Chain

abbrev Names := List (String × Expr)

def concrete (x y : Bits) (locals : Names) : Env :=
  locals.map fun (key,e) => (key,(value x y e).toNat)

theorem lookup {locals : Names} {key : String} {e : Expr}
    (h : locals.lookup key = some e) (x y : Bits) :
    (concrete x y locals).lookup key = some (value x y e).toNat := by
  induction locals with
  | nil => contradiction
  | cons head tail ih =>
    rcases head with ⟨k,v⟩
    by_cases eq : key = k
    · subst k
      simp at h
      cases h
      simp [concrete]
    simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] at h
    simpa only [concrete,List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr eq,
      Bool.false_eq_true,ite_false] using ih h

structure Result where
  tree : Expr
  work : Nat

def one (op : Unary) (v : Result) : Result := ⟨.unary op v.tree,v.work+1⟩
def two (op : Binary) (u v : Result) : Result := ⟨.binary op u.tree v.tree,u.work+v.work+1⟩

def resolve (locals : Names) : Nat → Term → Option Result
  | 0,_ => none
  | d+1,t =>
    match t with
    | .var 64 key => (locals.lookup key).map fun e => ⟨e,1⟩
    | .lit 64 n => if n < 2^64 then some ⟨.leaf (.literal (bits n)),1⟩ else none
    | .unary 64 "-" v => (resolve locals d v).map (one .neg)
    | .apply 64 "abs" [v] => (resolve locals d v).map (one .abs)
    | .apply 64 "sqrt" [v] => (resolve locals d v).map (one .sqrt)
    | .binary 64 s l r =>
      match [Binary.add,.sub,.mul,.div].find? (·.symbol == s),
        resolve locals d l,resolve locals d r with
      | some op,some u,some v => some (two op u v)
      | _,_,_ => none
    | _ => none

theorem resolve_sound {locals : Names} {d : Nat} {t : Term} {u : Result}
    (h : resolve locals d t = some u) (call : Invoke) (x y : Bits) :
    t.ty = 64 ∧ ∀ n, (evaluate call d (concrete x y locals) t).run (n + u.work) =
      .ok ((value x y u.tree).toNat,n) := by
  have exactBits (z : Bits) : bits z.toNat = z := by simp [bits]
  induction d generalizing t u with
  | zero => simp [resolve] at h
  | succ d ih =>
    rw [resolve.eq_def] at h
    dsimp only at h
    split at h
    · obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨rfl,fun n => ?_⟩
      rw [evaluate]
      simp only [lookup found x y]
      rfl
    · split at h
      · rename_i bound
        cases h
        refine ⟨rfl,fun n => ?_⟩
        simp only [value,Arg.value,bits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
        rfl
      cases h
    · obtain ⟨e,sub,rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨rfl,fun n => ?_⟩
      simp only [one,← Nat.add_assoc,evaluate,bound_ok (tick_ok _),bound_ok ((ih sub).2 n),exactBits]
      rfl
    · obtain ⟨e,sub,rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨rfl,fun n => ?_⟩
      rename_i _ v
      have args : ([v].mapM (evaluate call d (concrete x y locals))).run (n+e.work) =
          .ok ([(value x y e.tree).toNat],n) := by
        rw [List.mapM_cons,bound_ok ((ih sub).2 n)]; rfl
      simp only [one,← Nat.add_assoc,single_abs,single,bound_ok (tick_ok _),
        bound_ok args,(ih sub).1,builtin,exactBits]
      rfl
    · obtain ⟨e,sub,rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨rfl,fun n => ?_⟩
      rename_i _ v
      have args : ([v].mapM (evaluate call d (concrete x y locals))).run (n+e.work) =
          .ok ([(value x y e.tree).toNat],n) := by
        rw [List.mapM_cons,bound_ok ((ih sub).2 n)]; rfl
      simp only [one,← Nat.add_assoc,single_sqrt,single,bound_ok (tick_ok _),
        bound_ok args,(ih sub).1,builtin,exactBits]
      rfl
    · split at h
      · rename_i op l r found hl hr
        cases h
        have sym := List.find?_some found
        have notAnd : (op.symbol == "&&") = false := by cases op <;> rfl
        have notOr : (op.symbol == "||") = false := by cases op <;> rfl
        refine ⟨rfl,fun n => ?_⟩
        simp only [two,← beq_iff_eq.mp sym,show n+(l.work+r.work+1) = n+r.work+l.work+1 by omega,
          evaluate,bound_ok (tick_ok _),bound_ok ((ih hl).2 (n+r.work)),notAnd,notOr,
          Bool.false_and,Bool.false_eq_true,ite_false,bound_ok ((ih hr).2 n),(ih hl).1,
          beq_self_eq_true,ite_true,exactBits]
        cases op <;> rfl
      cases h
    cases h

def expand : Tree → Names → Option Result
  | .ret t, locals => resolve locals 128 t
  | .bind key t rest, locals => do
    let v ← resolve locals 128 t
    guard (count v.tree ≤ 120)
    let u ← expand rest ((key,v.tree)::locals)
    return ⟨u.tree,v.work+u.work⟩
  | .branch ..,_ => none

theorem expand_sound {locals : Names} {body : Tree} {u : Result}
    (h : expand body locals = some u) (call : Invoke) (x y : Bits) (n : Nat) :
    (execute call body (concrete x y locals)).run (n+u.work) = .ok ((value x y u.tree).toNat,n) := by
  induction body generalizing locals u with
  | branch => contradiction
  | ret t => exact (resolve_sound (d := 128) (t := t) (locals := locals) h call x y).2 n
  | bind key t rest ih =>
    rw [expand] at h
    simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,guard] at h
    obtain ⟨v,found,_,_,r,tail,eq⟩ := h
    cases eq
    rw [execute,show n+(v.work+r.work) = n+r.work+v.work by omega,
        bound_ok ((resolve_sound found call x y).2 (n+r.work))]
    exact ih tail

#print axioms expand_sound
end Sator.FloatSource.Bindings
