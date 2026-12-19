import KernelFill

/-! Successive calls to the Wasm vector allocator, without intervening
    stores. Only the original free region needs to be zero-initialized.
    Later calls preserve every length and every earlier checked load. -/
namespace Sator.KernelSource.Web.Heap.Fill
open Core Address

abbrev Requests := List (W × W)

def footprint : Requests → Nat
  | [] => 0
  | (n,_)::rest => 4*(n.toNat+1) + footprint rest

def allocateMany : Memory → W → Requests → Option (W × Memory)
  | m,p,[] => some (p,m)
  | m,p,(n,v)::rest => do
    let (_,next,out) ← allocateVector m p n v
    allocateMany out next rest

def Available (m : Memory) (p : W) : Prop :=
  heapStart ≤ p.toNat ∧ p.toNat ≤ heapEnd ∧ p.toNat % 4 = 0 ∧
    ∀ a : W, p.toNat ≤ a.toNat → a.toNat < heapEnd → a.toNat % 4 = 0 → m a = some 0

def Vectors (m : Memory) : Nat → Requests → Prop
  | _,[] => True
  | base,(n,v)::rest =>
    (∃ p : W, p.toNat = base ∧ m p = some n ∧
      ∀ i : W, load m p i = if i.toNat < n.toNat then some v else none) ∧
    Vectors m (base + 4*(n.toNat+1)) rest

theorem reserve_one {m : Memory} {p n : W} (v : W) (free : Available m p)
    (space : p.toNat + 4*(n.toNat+1) ≤ heapEnd) :
    ∃ next out, allocateVector m p n v = some (p,next,out) ∧
      next.toNat = p.toNat + 4*(n.toNat+1) ∧ Available out next ∧
      (∀ a : W, a.toNat < p.toNat → out a = m a) ∧ out p = some n ∧
      ∀ i : W, load out p i = if i.toNat < n.toNat then some v else none := by
  obtain ⟨lo,_,aligned,zero⟩ := free
  have fresh : v = 0 → ∀ i, i < n.toNat → m (cell p i) = some 0 := by
    intro _ i inside
    apply zero <;> rw [cell_address space inside] <;> omega
  obtain ⟨next,out,ok,advance,header,read,other⟩ := vector_spec m p n v lo space fresh
  refine ⟨next,out,ok,advance,⟨by omega,by omega,by omega,?_⟩,?_,header,read⟩
  · intro a start stop multiple
    refine Eq.trans (other a (by intro h; subst a; omega) ?_) (zero a (by omega) stop multiple)
    intro i inside eq
    subst a
    rw [cell_address space inside] at start
    omega
  · intro a earlier
    refine other a (by intro h; subst a; omega) ?_
    intro i inside eq
    subst a
    rw [cell_address space inside] at earlier
    omega

theorem sequence_ok (requests : Requests) {m : Memory} {p : W}
    (free : Available m p) (space : p.toNat + footprint requests ≤ heapEnd) :
    ∃ last out, allocateMany m p requests = some (last,out) ∧
      last.toNat = p.toNat + footprint requests ∧ Available out last ∧
      (∀ a : W, a.toNat < p.toNat → out a = m a) ∧ Vectors out p.toNat requests := by
  induction requests generalizing m p with
  | nil => exact ⟨p,m,rfl,rfl,free,fun _ _ => rfl,trivial⟩
  | cons head rest ih =>
    obtain ⟨n,v⟩ := head
    rw [footprint] at space
    have fits : p.toNat + 4*(n.toNat+1) ≤ heapEnd := by omega
    obtain ⟨next,mid,stepOk,advance,available,before,header,read⟩ := reserve_one v free fits
    obtain ⟨last,out,run,total,remain,preserved,tail⟩ := ih available (by omega)
    have saved : out p = some n := (preserved p (by omega)).trans header
    refine ⟨last,out,?_,?_,remain,fun a h => (preserved a (by omega)).trans (before a h),
      ⟨p,rfl,saved,?_⟩,?_⟩
    · simp [allocateMany,stepOk,run]
    · rw [footprint]; omega
    · intro i
      rw [← read i]
      by_cases inside : i.toNat < n.toNat
      · obtain ⟨a,access1,addr,_,_⟩ := Address.access out p i n saved fits inside
        obtain ⟨b,access2,addr',_,_⟩ := Address.access mid p i n header fits inside
        have eq : b = a := BitVec.eq_of_toNat_eq (addr'.trans addr.symm)
        subst b
        rw [load,load,access1,access2]
        exact preserved a (by omega)
      · rw [load,load,Address.trap out p i n saved (by omega),Address.trap mid p i n header (by omega)]
        rfl
    · rw [← advance]; exact tail

theorem sequence_overflow (requests : Requests) {m : Memory} {p : W}
    (free : Available m p) (tooLarge : heapEnd < p.toNat + footprint requests) :
    allocateMany m p requests = none := by
  induction requests generalizing m p with
  | nil => rw [footprint] at tooLarge; have := free.2.1; omega
  | cons head rest ih =>
    obtain ⟨n,v⟩ := head
    rw [footprint] at tooLarge
    by_cases fits : p.toNat + 4*(n.toNat+1) ≤ heapEnd
    · obtain ⟨next,mid,ok,advance,available,_⟩ := reserve_one v free fits
      simp [allocateMany,ok,ih available (by omega)]
    · simp [allocateMany,no_capacity m p n v free.2.1 (by omega)]

#print axioms sequence_ok
#print axioms sequence_overflow
end Sator.KernelSource.Web.Heap.Fill
