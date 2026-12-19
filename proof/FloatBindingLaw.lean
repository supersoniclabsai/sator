import FloatBindings
import FloatLawCheck

namespace Sator.FloatSource.Bindings
open Binary64 Machine.Primitive Machine.Formula Machine.Chain ExactLaw

def inputs (a b : String) : Names := [(a,.leaf .first),(b,.leaf .second)]

def normalize (f : Function) : Option Expr :=
  match f.decl.args with
  | [(a,64),(b,64)] => do
    guard (a != b && f.decl.ret == 64)
    let r ← expand f.body (inputs a b)
    guard (count r.tree ≤ 120 ∧ r.work ≤ 50000)
    return r.tree
  | _ => none

theorem normalized {f : Function} {e : Expr} (ok : normalize f = some e) :
    f.decl.ret = 64 ∧ ∃ a b work, f.decl.args = [(a,64),(b,64)] ∧ a ≠ b ∧
    expand f.body (inputs a b) = some ⟨e,work⟩ ∧ count e ≤ 120 ∧ work ≤ 50000 := by
  unfold normalize at ok
  split at ok
  · rename_i a b params
    simp only [guard,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff] at ok
    obtain ⟨_,valid,⟨e,work⟩,found,_,small,eq⟩ := ok
    split at valid <;> try contradiction
    split at small <;> try contradiction
    rename_i good bound
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at good
    cases eq
    exact ⟨good.2,a,b,work,params,good.1,found,bound⟩
  contradiction

theorem source {f : Function} {e : Expr} (ok : normalize f = some e) (fs : List Function)
    (x y : Bits) : applyMethod fs f [x.toNat,y.toNat] = .ok (value x y e).toNat := by
  obtain ⟨_,a,b,w,params,_,found,_,bound⟩ := normalized ok
  have ran := expand_sound found (invoke fs 128) x y (100000-w)
  dsimp only at ran
  rw [Nat.sub_add_cancel (by omega)] at ran
  unfold applyMethod
  rw [params]
  change (execute (invoke fs 128) f.body (concrete x y (inputs a b))).run' 100000 = _
  unfold StateT.run at ran
  rw [StateT.run',ran]
  rfl

/-- The canonical operand names are private to the symbolic comparison. -/
def agrees (e : Expr) (op : Op) : Bool :=
  match resolve (inputs "x" "y") 128 (expression op "x" "y") with
  | none => false
  | some r => decide (e = r.tree)

theorem agrees_sound {e : Expr} {op : Op} (h : agrees e op) (x y : Bits) :
    value x y e = eval op x y := by
  unfold agrees at h
  split at h
  · contradiction
  rename_i r expanded
  have eq := of_decide_eq_true h
  let call := invoke [] 128
  have a := (resolve_sound expanded call x y).2 241
  obtain ⟨_,_,b⟩ := expression_run call op "x" "y" (by decide) x y (241 + r.work) (by omega)
  rw [eq]
  exact BitVec.eq_of_toNat_eq (congrArg Prod.fst (Except.ok.inj (a.symm.trans b)))

theorem realizes {f : Function} {e : Expr} {op : Op}
    (ok : normalize f = some e) (same : agrees e op) : Realizes f op 50000 := by
  obtain ⟨_,a,b,w,params,_,found,_,bound⟩ := normalized ok
  refine ⟨a,b,params,?_⟩
  intro call x y n room
  have ran := expand_sound found call x y (n-w)
  dsimp only at ran
  rw [Nat.sub_add_cancel (by omega),agrees_sound same] at ran
  exact ⟨n-w,by omega,ran⟩

def reference (f : Function) (op : Op) : Bool :=
  sourceGate op f || (normalize f).any (fun e => agrees e op)

theorem reference_sound {f : Function} {op : Op} (ok : reference f op)
    (fs : List Function) (x y : Bits) :
    applyMethod fs f [x.toNat,y.toNat] = .ok (eval op x y).toNat := by
  rcases Bool.or_eq_true_iff.mp ok with direct | localOk
  · obtain ⟨_,_,_,args,ne,body⟩ := source_sound direct
    exact Machine.Primitive.source_run _ _ _ _ _ args body ne x y
  cases norm : normalize f with
  | none => simp [norm] at localOk
  | some e =>
    rw [norm] at localOk
    rw [source norm,agrees_sound (e := e) (op := op) localOk]

#print axioms reference_sound
end Sator.FloatSource.Bindings
