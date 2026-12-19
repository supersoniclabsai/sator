import KernelMachine
import KernelFill

/-! Relate the executable word array to the memory seen by the actual
    encoded runtime routines. Unallocated linear memory is zero. -/
namespace Sator.KernelSource.Web.Machine
open Heap Heap.Fill

def Valid (h : Store) : Prop := heapStart ≤ 4*h.size ∧ 4*h.size ≤ heapEnd

def Represents (h : Store) (m : Address.Memory) : Prop :=
  ∀ a : W, a.toNat % 4 = 0 → a.toNat < heapEnd → m a = some (h[a.toNat / 4]?.getD 0)

def memory (h : Store) : Address.Memory := fun a => some (h[a.toNat / 4]?.getD 0)

theorem memory_rep (h : Store) : Represents h (memory h) := fun _ _ _ => rfl

theorem start_valid {input : List Nat} {h : Store} (ok : start input = some h) :
    Valid h ∧ h.size = heapStart / 4 := by
  unfold start at ok
  split at ok
  · rename_i small
    cases ok
    simp only [Valid,Array.size_append,Array.size_replicate,List.size_toArray,
      List.length_map,List.length_cons]
    unfold heapStart heapEnd at *
    omega
  · contradiction

theorem cursor_eq {h : Store} (valid : Valid h) : (cursor h).toNat = 4*h.size := by
  have hi := valid.2
  unfold heapEnd at hi
  rw [cursor,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem read_rep {h : Store} {m : Address.Memory} {p v : W}
    (valid : Valid h) (rep : Represents h m) (ok : readWord h p = some v) : m p = some v := by
  unfold readWord at ok
  split at ok
  · rename_i aligned
    obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp ok
    have hi := valid.2
    rw [rep p (by simpa using aligned) (by omega),ok]
    rfl
  · contradiction

theorem store_rep {h h' : Store} {m : Address.Memory} {p v : W}
    (valid : Valid h) (rep : Represents h m) (ok : storeWord h p v = some h') :
    Valid h' ∧ Represents h' (write m p v) := by
  unfold storeWord at ok
  split at ok
  · rename_i enabled
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at enabled
    cases ok
    constructor
    · simpa only [Valid,Array.size_setIfInBounds] using valid
    intro a aligned hi
    rw [Array.getElem?_setIfInBounds,write]
    by_cases eq : a = p
    · subst a
      simp [enabled.2]
    · have ne : p.toNat / 4 ≠ a.toNat / 4 := by
        intro same
        exact eq (BitVec.eq_of_toNat_eq (by omega))
      rw [ite_eq_right eq,ite_eq_right ne,rep a aligned hi]
  · contradiction

theorem address_rep {h : Store} {m : Address.Memory} {p n : W}
    (valid : Valid h) (rep : Represents h m) (length : readWord h p = some n) (i : W) :
    addressOf h p i = Address.run checkedAddress m p i := by
  rw [Address.evaluate,read_rep valid rep length]
  unfold addressOf
  rw [length]
  rfl

theorem allocated_rep {h : Store} {m : Address.Memory} (n v : W)
    (valid : Valid h) (rep : Represents h m)
    (space : 4*(h.size+1+n.toNat) ≤ heapEnd) :
    ∃ h' out, allocateWords h n v = some h' ∧ Valid h' ∧ Represents h' out ∧
      allocateVector m (cursor h) n v = some (cursor h,cursor h',out) := by
  have cur := cursor_eq valid
  have lo := valid.1
  have fits : (cursor h).toNat + 4*(n.toNat+1) ≤ heapEnd := by omega
  have elem (i : Nat) (lt : i < n.toNat) :
      (cell (cursor h) i).toNat = 4*(h.size+1+i) := by
    rw [cell_address fits lt]
    omega
  have fresh : v = 0 → ∀ i, i < n.toNat → m (cell (cursor h) i) = some 0 := by
    intro _ i lt
    have pos := elem i lt
    rw [rep _ (by omega) (by omega),Array.getElem?_eq_none (by omega)]
    rfl
  obtain ⟨r,out,alloc,done,saved,next,length,fill,other⟩ :=
    initialized m (cursor h) n v (by omega) fits fresh
  let h' := h.push n ++ Array.replicate n.toNat v
  have size : h'.size = h.size+1+n.toNat := by
    simp only [h',Array.size_append,Array.size_push,Array.size_replicate]
  have good : Valid h' := by unfold Valid; omega
  have bump : r.cursor = cursor h' := by
    apply BitVec.eq_of_toNat_eq
    rw [cursor_eq good]
    omega
  refine ⟨h',out,?_,good,?_,?_⟩
  · exact ite_eq_left space
  · intro a aligned hi
    change out a = some ((h.push n ++ Array.replicate n.toNat v)[a.toNat / 4]?.getD 0)
    rw [Array.getElem?_append,Array.getElem?_push,Array.size_push,Array.getElem?_replicate]
    by_cases eq : a = cursor h
    · subst a
      rw [length,ite_eq_left (by omega),ite_eq_left (by omega)]
      rfl
    have different : a.toNat ≠ (cursor h).toNat := fun e => eq (BitVec.eq_of_toNat_eq e)
    by_cases inBlock : h.size < a.toNat / 4 ∧ a.toNat / 4 < h.size + 1 + n.toNat
    · let i := a.toNat / 4 - (h.size+1)
      have lt : i < n.toNat := by unfold i; omega
      have pos := elem i lt
      have atCell : a = cell (cursor h) i := BitVec.eq_of_toNat_eq (by rw [pos]; unfold i; omega)
      rw [ite_eq_right (by omega),ite_eq_left (by omega),atCell,fill.1 i lt]
      rfl
    have outside : ∀ i, i < n.toNat → a ≠ cell (cursor h) i := by
      intro i lt equal
      have pos := elem i lt
      rw [← equal] at pos
      omega
    rw [other a eq outside,rep a aligned hi]
    split
    · rw [ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega),Array.getElem?_eq_none (by omega)]
  · simp [allocateVector,alloc,done,saved,bump]

theorem allocation_trap {h : Store} (m : Address.Memory) (n v : W) (valid : Valid h)
    (failed : allocateWords h n v = none) : allocateVector m (cursor h) n v = none := by
  have cur := cursor_eq valid
  have hi := valid.2
  unfold allocateWords at failed
  split at failed
  · contradiction
  exact no_capacity m _ n v (by omega) (by omega)

end Sator.KernelSource.Web.Machine
