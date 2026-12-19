import KernelCuda

/-! Device-resident ownership, loop transfers and modular reductions. -/
namespace Sator.DeviceFlow
open Kernel Kernel.Cuda

structure Value where
  count : Nat
  width : Nat
  rows : Rows count width

def keep (x : Value) : Value := ⟨x.count,x.width,resident x.rows⟩

theorem identity (x : Value) : keep x = x := by rw [keep, retained]

abbrev State := Nat → Value
def flip (a b : Nat) (s : State) : State :=
  fun i => if i = a then s b else if i = b then s a else s i

theorem swap_all (a b : Nat) (s : State) :
    flip a b s a = s b ∧ flip a b s b = s a ∧ flip a b (flip a b s) = s := by
  refine ⟨by simp [flip],?_,?_⟩
  · unfold flip
    grind
  · funext i
    unfold flip
    grind

def encode (held : Nat → Bool) (s : State) : State :=
  fun i => if held i then keep (s i) else s i

theorem unchanged (held : Nat → Bool) (s : State) : encode held s = s := by
  funext i
  simp [encode, identity]

def stepAll : List (State → Option State) → State → Option State
  | [], s => some s
  | f :: fs, s => (f s).bind (stepAll fs)

def onDevice (held : Nat → Bool) (f : State → Option State) (s : State) :=
  (f (encode held s)).map (encode held)

theorem iterations (held : Nat → Bool) (steps : List (State → Option State)) (s : State) :
    stepAll (steps.map (onDevice held)) (encode held s) = stepAll steps s := by
  have same : onDevice held = id := by
    funext f x
    simp [onDevice, unchanged,show encode held = id from funext (unchanged held)]
  simp [same, unchanged]

inductive Path (edges : Nat → Nat → Prop) : Nat → Nat → Prop
  | start (a : Nat) : Path edges a a
  | step {a b c} : Path edges a b → edges b c → Path edges a c

theorem connected {held : Nat → Bool}
    (edges : Nat → Nat → Prop) (links : ∀ a b, edges a b → held a = held b)
    {a b : Nat} (path : Path edges a b) :
    held a = held b := by
  induction path with
  | start => rfl
  | step _ h ih => exact ih.trans (links _ _ h)

theorem own_swap {α : Type} (live : Nat → α) (unique : Function.Injective live) (a b : Nat) :
    Function.Injective (fun i => live (if i=a then b else if i=b then a else i)) := by
  intro i j equal
  have e := unique equal
  grind

theorem head_total (x : Word) (xs : List Word) : total id (x :: xs) = x + total id xs := by
  change List.foldl (fun v w => v + id w) 0 (x :: xs) = _
  rw [List.foldl_cons, id_eq, initial, accumulate]

theorem serial {xs ys : List Word} (perm : xs.Perm ys) :
    total id xs = total id ys := by
  induction perm with
  | nil => rfl
  | cons x h ih => rw [head_total, head_total, ih]
  | swap x y rest =>
    simp only [head_total]
    rw [← BitVec.add_assoc,BitVec.add_comm y x,BitVec.add_assoc]
  | trans _ _ x y => exact x.trans y

theorem halves (xs ys : List Word) (equal : xs.length = ys.length) :
    total id (List.zipWith (· + ·) xs ys) = total id (xs ++ ys) := by
  have append : ∀ a b : List Word,
      total id (a ++ b) = total id a + total id b := by
    intro a b
    unfold total
    rw [List.foldl_append]
    exact accumulate id b _
  rw [append]
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp [total] at *
  | cons x xs ih =>
    cases ys with
    | nil => simp at equal
    | cons y ys =>
      rw [List.zipWith_cons_cons,head_total,head_total,head_total,ih _ (by simpa using equal)]
      simp only [BitVec.add_assoc]
      rw [← BitVec.add_assoc y (total id xs),BitVec.add_comm y (total id xs),BitVec.add_assoc]

theorem padding (xs : List Word) (n : Nat) :
    total id (xs ++ List.replicate n 0) = total id xs := by
  unfold total
  rw [List.foldl_append]
  generalize xs.foldl _ _ = acc
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, BitVec.add_zero] using ih

theorem atomic_result (groups : List (List Word)) (published : List Word)
    (order : published.Perm (groups.map (total id))) :
    total id published = total id groups.flatten :=
  (serial order).trans (sum_chunks id groups)

theorem split_index (i : Nat) : 128*(i/128) + i%128 = i ∧ i%128 < 128 := by omega

#print axioms swap_all
#print axioms iterations
#print axioms connected
#print axioms own_swap
#print axioms halves
#print axioms padding
#print axioms atomic_result
end Sator.DeviceFlow
