import KernelStore

/-! Refinement of the dense replay store by Wasm word memory. The linear
    machine uses byte offsets, an explicit heap global, and the encoded
    address and allocator routines. Both machines reject direct accesses
    outside the aligned, allocated prefix, including the free region. -/
namespace Sator.KernelSource.Web.Machine.Linear
open Heap Heap.Fill

structure State where
  top : W
  mem : Address.Memory

def initial (h : Store) : State := ⟨cursor h,memory h⟩

structure Rel (h : Store) (s : State) : Prop where
  valid : Valid h
  top : s.top = cursor h
  words : Represents h s.mem

theorem initial_rel {h : Store} (valid : Valid h) : Rel h (initial h) :=
  ⟨valid,rfl,memory_rep h⟩

def accessible (s : State) (p : W) : Bool :=
  p.toNat % 4 == 0 && p.toNat < s.top.toNat

/-- Read back the allocated prefix for transfer snapshots and the ABI.
    This projection is used only in the specification. -/
def snapshot (s : State) : Store :=
  Array.ofFn fun i : Fin (s.top.toNat / 4) => (s.mem (word (4*i.val))).getD 0

theorem top_eq {h : Store} {s : State} (rel : Rel h s) : s.top.toNat = 4*h.size := by
  rw [rel.top,cursor_eq rel.valid]

theorem snapshot_eq {h : Store} {s : State} (rel : Rel h s) : snapshot s = h := by
  have hi := rel.valid.2
  have top := top_eq rel
  unfold snapshot
  apply Array.ext
  · rw [Array.size_ofFn]; omega
  intro i _ inside
  have pos : (word (4*i)).toNat = 4*i := by
    unfold heapEnd at hi
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [Array.getElem_ofFn]
  have get := rel.words (word (4*i)) (by rw [pos]; omega) (by rw [pos]; omega)
  rw [get,pos,show 4*i/4 = i by omega,Array.getElem?_eq_getElem inside]
  rfl

theorem access_eq {h : Store} {s : State} (rel : Rel h s) (p : W) :
    accessible s p = (p.toNat % 4 == 0 && p.toNat / 4 < h.size) := by
  simp only [accessible,top_eq rel,show (p.toNat < 4*h.size) = (p.toNat / 4 < h.size) from propext (by omega)]

theorem read_eq {h : Store} {s : State} (rel : Rel h s) (p : W) :
    (if accessible s p then s.mem p else none) = readWord h p := by
  have hi := rel.valid.2
  unfold readWord
  rw [access_eq rel]
  by_cases aligned : p.toNat % 4 = 0
  · by_cases inside : p.toNat / 4 < h.size
    · simp [aligned,inside,rel.words p aligned (by omega)]
    · simp [aligned,inside]
  · simp [aligned]

theorem address_eq {h : Store} {s : State} (rel : Rel h s) (p i : W) :
    (if accessible s p then Address.run checkedAddress s.mem p i else none) = addressOf h p i := by
  cases len : readWord h p with
  | some n =>
    have eq := read_eq rel p
    rw [len] at eq
    split at eq
    · rename_i inside
      rw [ite_eq_left inside,address_rep rel.valid rel.words len]
    contradiction
  | none =>
    have eq := read_eq rel p
    rw [len] at eq
    simp only [addressOf,len,Option.bind_eq_bind,Option.bind_none]
    split
    · rename_i inside
      rw [ite_eq_left inside] at eq
      rw [Address.evaluate,eq]
    rfl

theorem store_ok {h h' : Store} {s : State} {p v : W} (rel : Rel h s)
    (stored : storeWord h p v = some h') : Rel h' ⟨s.top,write s.mem p v⟩ := by
  obtain ⟨good,words⟩ := store_rep rel.valid rel.words stored
  refine ⟨good,?_,words⟩
  unfold storeWord at stored
  split at stored <;> try contradiction
  cases stored
  simp [cursor,rel.top]

def handle : Handler State
  | .plain,r,s,t => some (r,s,t)
  | .load p,r,s,t => do
    let v ← (if accessible s p then s.mem p else none)
    return (r.push v,s,t)
  | .store p v,r,s,t =>
    if accessible s p then some (r,⟨s.top,write s.mem p v⟩,t) else none
  | .address p i,r,s,t => do
    let a ← (if accessible s p then Address.run checkedAddress s.mem p i else none)
    return (r.push a,s,t)
  | .alloc n v,r,s,t => do
    let (p,next,out) ← allocateVector s.mem s.top n v
    return (r.push p,⟨next,out⟩,t)
  | .observe id back vs,r,s,t => some (r,s,capture t id back vs (snapshot s))

/-- Agreement includes failure. A successful step has the same control
    state and transfer history and preserves the memory relation. -/
def SameStep (a : Option (StepResult Store)) (b : Option (StepResult State)) : Prop :=
  match a with
  | none => b = none
  | some (r,h,t) => ∃ s, b = some (r,s,t) ∧ Rel h s

theorem step {h : Store} {s : State} (rel : Rel h s) (op : Effect) (r : Registers) (t : Transfers) :
    SameStep (dense op r h t) (handle op r s t) := by
  cases op with
  | plain => exact ⟨s,rfl,rel⟩
  | observe id back vs =>
    rw [dense,handle,snapshot_eq rel]
    exact ⟨s,rfl,rel⟩
  | load p =>
    rw [dense,handle,read_eq rel]
    cases readWord h p
    · rfl
    · exact ⟨s,rfl,rel⟩
  | address p i =>
    rw [dense,handle,address_eq rel]
    cases addressOf h p i
    · rfl
    · exact ⟨s,rfl,rel⟩
  | store p v =>
    rw [dense,handle,access_eq rel]
    by_cases ok : (p.toNat % 4 == 0 && p.toNat / 4 < h.size) = true
    · have saved : storeWord h p v = some (h.setIfInBounds (p.toNat / 4) v) := ite_eq_left ok
      rw [saved,ite_eq_left ok]
      exact ⟨_,rfl,store_ok rel saved⟩
    · rw [storeWord,ite_eq_right ok,ite_eq_right ok]
      rfl
  | alloc n v =>
    rw [dense,handle,rel.top]
    by_cases space : 4*(h.size+1+n.toNat) ≤ heapEnd
    · obtain ⟨next,out,d,valid,rep,l⟩ := allocated_rep n v rel.valid rel.words space
      rw [d,l]
      exact ⟨_,rfl,valid,rfl,rep⟩
    · have fail : allocateWords h n v = none := ite_eq_right space
      rw [fail,allocation_trap s.mem n v rel.valid fail]
      rfl

def SameExit (a : Option (Exit Store)) (b : Option (Exit State)) : Prop :=
  match a with
  | none => b = none
  | some ((stack,h),t) => ∃ s, b = some ((stack,s),t) ∧ Rel h s

theorem drive_eq (book : Array Func) (fuel : Nat) (r : Registers) (t : Transfers)
    {h : Store} {s : State} (rel : Rel h s) :
    SameExit (drive dense book fuel r h t) (drive handle book fuel r s t) := by
  induction fuel generalizing r t h s with
  | zero => rfl
  | succ fuel ih =>
    rw [drive,drive]
    cases dispatch book r with
    | none => rfl
    | some tr =>
      cases tr with
      | done stack => exact ⟨s,rfl,rel⟩
      | more op next =>
        have sim := step rel op next t
        simp only
        cases hd : dense op next h t with
        | none =>
          rw [hd] at sim
          rw [show handle op next s t = none from sim]
          rfl
        | some out =>
          obtain ⟨next',h',t'⟩ := out
          rw [hd] at sim
          obtain ⟨s',hl,same⟩ := sim
          rw [hl]
          exact ih next' t' same

theorem run_eq (book : Array Func) (entry : Nat) (args : List W) (fuel : Nat)
    {h : Store} {s : State} (rel : Rel h s) :
    SameExit (runTraced book entry args h fuel) (runWith handle book entry args s fuel) := by
  unfold runTraced runWith
  cases book[entry]? with
  | none => rfl
  | some f =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases enter f args with
    | none => rfl
    | some ls => exact drive_eq book fuel ⟨f,0,ls,[],[]⟩ (some []) rel

#print axioms run_eq
end Sator.KernelSource.Web.Machine.Linear
