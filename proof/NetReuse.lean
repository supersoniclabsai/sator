import Std

/-! A bin holds only identities of cleared, privately owned vectors. -/
namespace Sator.NetReuse

structure Buffer (α : Type) where
  token : Nat
  capacity : Nat
  items : List α

variable {α β : Type}

def good (bin : List Nat) := bin.Nodup ∧ bin.length ≤ 32

def accepts (size : Nat) (bin : List Nat) (space : Bool) :=
  decide (1 ≤ size ∧ size ≤ 17 ∧ bin.length < 32) && space

def give (b : Buffer α) (bin : List Nat) (space : Bool) :=
  if accepts b.capacity bin space then b.token :: bin else bin

def take (α : Type) (size : Nat) : List Nat → Option (Buffer α × List Nat)
  | [] => none
  | t :: rest => some (⟨t,size,[]⟩,rest)

theorem returned {b : Buffer α} {bin : List Nat} (g : good bin)
    (unique : b.token ∉ bin) (space : Bool) :
    good (give b bin space) := by
  unfold give
  split
  · rename_i ok
    simp [accepts] at ok
    exact ⟨List.nodup_cons.mpr ⟨unique, g.1⟩, by simp; omega⟩
  · exact g

theorem refused (b : Buffer α) (bin : List Nat) (space : Bool)
    (skip : b.capacity = 0 ∨ 17 < b.capacity ∨ 32 ≤ bin.length ∨ space = false) :
    give b bin space = bin := by
  unfold give
  split
  · rename_i yes
    simp [accepts] at yes
    grind
  · rfl

theorem empty_checkout (b : Buffer α) (bin : List Nat) (space : Bool)
    (ok : accepts b.capacity bin space) :
    take α b.capacity (give b bin space) = some (⟨b.token,b.capacity,[]⟩,bin) := by
  simp [give,ok,take]

theorem handed_out {size : Nat} {bin rest : List Nat} {b : Buffer α}
    (g : good bin) (got : take α size bin = some (b,rest)) :
    good rest ∧ b.token ∉ rest ∧ b.token :: rest = bin ∧
    b.items = [] ∧ b.capacity = size := by
  cases bin with
  | nil => contradiction
  | cons t tail =>
    simp [take] at got
    rcases got with ⟨rfl,rfl⟩
    simp [good] at g ⊢
    exact ⟨⟨g.1.2,by omega⟩,g.1.1⟩

theorem same_result {size : Nat} {bin rest : List Nat} {b : Buffer α}
    (g : good bin) (got : take α size bin = some (b,rest))
    (items : List α) (next : List α → Option β) :
    next (b.items ++ items) = next items := by
  have clean := (handed_out g got).2.2.2.1
  rw [clean, List.nil_append]

theorem bounded_payload (width : Nat) (bins : Nat → List Nat)
    (bounded : ∀ i, good (bins i)) :
    ((List.range 18).map (fun i => (bins i).length * i * width)).sum ≤ 4896 * width := by
  have aux (xs : List Nat) :
      (xs.map (fun i => (bins i).length * i * width)).sum ≤
        (xs.map (fun i => 32 * i)).sum * width := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (bounded i).2)) ih
  exact aux (List.range 18)

theorem endpoints (params : Nat) (outputs : List Nat)
    (maxOut : ∀ n ∈ outputs, n ≤ 2) :
    params + outputs.sum ≤ (params + outputs.length) * 2 := by
  induction outputs with
  | nil => simp; omega
  | cons n ns ih =>
    have x := maxOut n (by simp)
    have y := ih (fun k h => maxOut k (List.mem_cons_of_mem _ h))
    simp only [List.sum_cons,List.length_cons]
    omega

theorem prefix_size (entries : List α) (last : α) (small : entries.length ≤ 8) :
    (entries ++ [last]).length ≤ 9 := by simp; omega

theorem closure (captures : List α) (arg : α) (unused : List α) :
    ((captures ++ [arg]) ++ unused).take (captures.length+1) = captures ++ [arg] := by
  rw [show captures.length + 1 = (captures ++ [arg]).length by simp]
  exact List.take_left

#print axioms returned
#print axioms refused
#print axioms empty_checkout
#print axioms handed_out
#print axioms same_result
#print axioms bounded_payload
#print axioms endpoints
#print axioms prefix_size
#print axioms closure
end Sator.NetReuse
