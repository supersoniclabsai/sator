import FloatChainEval
import FloatChainWasm

/-! Ordered F64 trees. Count the exact number of visits independently
    of the depth bound. Evaluation never reassociates an operation. -/
namespace Sator.FloatSource.Machine.Formula
open Binary64 Chain

inductive Unary where
  | neg | abs | sqrt
  deriving DecidableEq

inductive Expr where
  | leaf (r : Arg)
  | unary (op : Unary) (v : Expr)
  | binary (op : Binary) (l r : Expr)
  deriving DecidableEq

def term (a b : String) : Expr → Term
  | .leaf r => r.term a b
  | .unary .neg e => .unary 64 "-" (term a b e)
  | .unary .abs e => .apply 64 "abs" [term a b e]
  | .unary .sqrt e => .apply 64 "sqrt" [term a b e]
  | .binary o l r => .binary 64 o.symbol (term a b l) (term a b r)

def Unary.apply : Unary → Bits → Bits
  | .neg => Soft64.neg
  | .abs => Soft64.abs
  | .sqrt => Soft64.sqrt

def value (x y : Bits) : Expr → Bits
  | .leaf r => r.value x y
  | .unary o e => o.apply (value x y e)
  | .binary o l r => o.apply (value x y l) (value x y r)

def cost : Expr → Nat
  | .leaf _ => 1
  | .unary _ e => cost e + 1
  | .binary _ l r => cost l + cost r + 1

def count : Expr → Nat
  | .leaf _ => 0
  | .unary _ e => count e + 1
  | .binary _ l r => count l + count r + 1

theorem cost_bound (e : Expr) : cost e ≤ count e * 2 + 1 := by
  induction e <;> simp only [cost,count] <;> omega

structure Plan where
  tree : Expr
  bound : count tree ≤ 120
  deriving DecidableEq

theorem Plan.size (p : Plan) : cost p.tree ≤ 241 := by
  have := p.bound
  have := cost_bound p.tree
  omega

def parse (a b : String) : Nat → Term → Option Expr
  | 0,_ => none
  | n+1,t =>
    match t with
    | .unary 64 "-" v => (parse a b n v).map (.unary .neg)
    | .apply 64 "abs" [v] => (parse a b n v).map (.unary .abs)
    | .apply 64 "sqrt" [v] => (parse a b n v).map (.unary .sqrt)
    | .binary 64 s l r =>
      match [Binary.add,.sub,.mul,.div].find? (·.symbol == s), parse a b n l, parse a b n r with
      | some op,some left,some right => some (.binary op left right)
      | _,_,_ => none
    | _ => (argument a b t).map .leaf

theorem parse_sound {a b : String} {n : Nat} {t : Term} {e : Expr}
    (ok : parse a b n t = some e) : t = term a b e := by
  induction n generalizing t e with
  | zero => contradiction
  | succ n ih =>
    rw [parse.eq_def] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [ih h]; rfl
    · obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [ih h]; rfl
    · obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [ih h]; rfl
    · split at ok
      · rename_i op l r found hl hr
        cases ok
        have sym := List.find?_some found
        rw [← beq_iff_eq.mp sym,ih hl,ih hr]; rfl
      contradiction
    · obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact argument_sound h

def recognize (a b : String) (t : Term) : Option Plan :=
  match parse a b 121 t with
  | some e => if h : count e ≤ 120 then some ⟨e,h⟩ else none
  | none => none

theorem recognize_sound {a b : String} {t : Term} {p : Plan}
    (ok : recognize a b t = some p) : t = term a b p.tree := by
  unfold recognize at ok
  split at ok
  · rename_i e parsed
    split at ok
    · cases ok
      exact parse_sound parsed
    contradiction
  contradiction

theorem ty (a b : String) (e : Expr) : (term a b e).ty = 64 := by
  cases e with
  | leaf r => cases r <;> rfl
  | unary o _ => cases o <;> rfl
  | binary => rfl

theorem run (call : Invoke) (a b : String) (ne : a ≠ b) (x y : Bits)
    (e : Expr) (d n : Nat) (hd : count e < d) :
    (evaluate call d (env a b x y) (term a b e)).run (n + cost e) =
      .ok ((value x y e).toNat,n) := by
  obtain ⟨d,rfl⟩ : ∃ m, d = m+1 := ⟨d-1,by omega⟩
  induction e generalizing d n with
  | leaf r => exact arg_run call d n a b x y r ne
  | unary o e ih =>
    rw [count] at hd
    obtain ⟨d,rfl⟩ : ∃ m, d = m+1 := ⟨d-1,by omega⟩
    have sub := ih n d (by omega)
    have hz : bits (value x y e).toNat = value x y e := by simp [bits]
    rw [cost,← Nat.add_assoc]
    cases o with
    | neg =>
      rw [term,evaluate,bound_ok (tick_ok _),bound_ok sub,hz]
      rfl
    | abs | sqrt =>
      have args : ([term a b e].mapM (evaluate call (d+1) (env a b x y))).run (n+cost e) =
          .ok ([(value x y e).toNat],n) := by
        rw [List.mapM_cons,bound_ok sub]; rfl
      rw [term]
      first | rw [single_abs] | rw [single_sqrt]
      unfold single
      rw [bound_ok (tick_ok _),bound_ok args,ty]
      simp only [builtin,hz]
      rfl
  | binary op l r left right =>
    rw [count] at hd
    obtain ⟨d,rfl⟩ : ∃ m, d = m+1 := ⟨d-1,by omega⟩
    have hl := left (n+cost r) d (by omega)
    have hr := right n d (by omega)
    have notAnd : (op.symbol == "&&") = false := by cases op <;> rfl
    have notOr : (op.symbol == "||") = false := by cases op <;> rfl
    have exactBits (z : Bits) : bits z.toNat = z := by simp [bits]
    rw [cost,show n+(cost l+cost r+1) = n+cost r+cost l+1 by omega,
        term,evaluate,bound_ok (tick_ok _),bound_ok hl]
    simp only [notAnd,notOr,Bool.false_and,Bool.false_eq_true,ite_false,
      bound_ok hr,ty,beq_self_eq_true,ite_true,exactBits]
    cases op <;> rfl

theorem source_run (fs : List Function) (f : Function) (p : Plan) (a b : String)
    (params : f.decl.args = [(a,64),(b,64)]) (body : f.body = .ret (term a b p.tree))
    (ne : a ≠ b) (x y : Bits) :
    applyMethod fs f [x.toNat,y.toNat] = .ok (value x y p.tree).toNat := by
  have bound := p.bound
  have size := p.size
  have executed := run (invoke fs 128) a b ne x y p.tree 128 (100000 - cost p.tree) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at executed
  unfold applyMethod
  rw [body,params]
  change (evaluate (invoke fs 128) 128 (env a b x y) (term a b p.tree)).run' 100000 = _
  unfold StateT.run at executed
  rw [StateT.run',executed]
  rfl

#print axioms recognize_sound
#print axioms source_run
end Sator.FloatSource.Machine.Formula
