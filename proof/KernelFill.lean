import KernelHeap

/-! Finish the bootstrap allocation routine. An iteration either exits
    the enclosing block or writes one word and branches back to the loop.
    Memory is addressed in bytes and holds aligned 32-bit words. -/
namespace Sator.KernelSource.Web.Heap.Fill
open Core WasmBytes Address

inductive Control where
  | done
  | again (memory : Memory) (count : W)

/-- The fixed enclosing if / block / loop and return of saved local 2. -/
def loopBody : Data → Option Data
  | 0x20::1::4::0x40::2::0x40::3::0x40::xs =>
    if xs.drop (xs.length - 6) == [11,11,11,0x20,2,11] then
      some (xs.take (xs.length - 6))
    else none
  | _ => none

def step (p value : W) : Data → Memory → W → List W → Option Control
  | 0x20::0::xs, m, n, s => step p value xs m n (n::s)
  | 0x20::1::xs, m, n, s => step p value xs m n (value::s)
  | 0x20::2::xs, m, n, s => step p value xs m n (p::s)
  | 0x22::0::xs, m, _, x::s => step p value xs m x (x::s)
  | 0x41::1::xs, m, n, s => step p value xs m n (1::s)
  | 0x45::xs, m, n, x::s => step p value xs m n ((if x = 0 then 1 else 0)::s)
  | 0x6b::xs, m, n, y::x::s => step p value xs m n ((x-y)::s)
  | 0x0d::1::xs, m, n, [c] => if c = 0 then step p value xs m n [] else some .done
  | 0x10::0::xs, m, n, i::a::s =>
    match Address.run checkedAddress m a i with
    | some addr => step p value xs m n (addr::s)
    | none => none
  | 0x36::2::0::xs, m, n, v::a::s => step p value xs (write m a v) n s
  | [0x0c,0], m, n, [] => some (.again m n)
  | _, _, _, _ => none

def loop (code : Data) (p value : W) : Nat → Memory → W → Option Memory
  | 0, _, _ => none
  | fuel+1, m, n =>
    match step p value code m n [] with
    | none => none
    | some .done => some m
    | some (.again next k) => loop code p value fuel next k

def body : Data := [32,0,69,13,1,32,2,32,0,65,1,107,34,0,16,0,32,1,54,2,0,12,0]

def cell (p : W) (i : Nat) := BitVec.ofNat 32 (p.toNat + 4*(i+1))

theorem cell_address {p size : W} {i : Nat}
    (space : p.toNat + 4*(size.toNat+1) ≤ heapEnd) (inside : i < size.toNat) :
    (cell p i).toNat = p.toNat + 4*(i+1) := by
  rw [cell,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (access_fits space inside).2.2]

theorem cell_ne {p size : W} {i : Nat}
    (space : p.toNat + 4*(size.toNat+1) ≤ heapEnd) (inside : i < size.toNat) :
    cell p i ≠ p := by
  intro eq
  have h := cell_address space inside
  rw [eq] at h
  omega

theorem iteration (p value n : W) (m : Memory) (nonzero : n ≠ 0) (addr : W)
    (ok : Address.run checkedAddress m p (n-1) = some addr) :
    step p value body m n [] = some (.again (write m addr value) (n-1)) := by
  change n ≠ 0#32 at nonzero
  change Address.run checkedAddress m p (n-1#32) = some addr at ok
  simp [body,step,nonzero,ok]

def Filled (before after : Memory) (p value : W) (k : Nat) : Prop :=
  (∀ i, i < k → after (cell p i) = some value) ∧
  (∀ a, (∀ i, i < k → a ≠ cell p i) → after a = before a)

theorem loop_correct (p value size : W) (space : p.toNat + 4*(size.toNat+1) ≤ heapEnd)
    (k : Nat) (m : Memory) (n : W) (length : m p = some size)
    (remaining : n.toNat = k) (limit : k ≤ size.toNat) :
    ∃ out, loop body p value (k+1) m n = some out ∧ Filled m out p value k := by
  induction k generalizing m n with
  | zero =>
    have z : n = 0 := BitVec.eq_of_toNat_eq remaining
    subst n
    refine ⟨m,?_,?_,?_⟩
    · rfl
    · intro i h
      omega
    · intro a _
      rfl
  | succ k ih =>
    have nz : n ≠ 0 := by
      intro e
      subst n
      simp at remaining
    have one : (1 : W).toNat = 1 := by decide
    have le : (1 : W) ≤ n := by rw [BitVec.le_def,one]; omega
    have dec : (n - 1).toNat = k := by rw [BitVec.toNat_sub_of_le le,one]; omega
    have small : k < size.toNat := limit
    obtain ⟨addr,ok,eq,_,_⟩ := Address.access m p (n-1) size length space (by omega)
    have atCell : addr = cell p k := by
      apply BitVec.eq_of_toNat_eq
      rw [eq,dec,cell_address space small]
    subst addr
    have length' : write m (cell p k) value p = some size := by
      simp [write,Ne.symm (cell_ne space small),length]
    obtain ⟨out,run,fill,unchanged⟩ := ih _ _ length' dec (by omega)
    refine ⟨out,?_,?_,?_⟩
    · rw [loop,iteration p value n m nz _ ok]
      exact run
    · intro i lt
      by_cases earlier : i < k
      · exact fill i earlier
      have same : i = k := by omega
      subst i
      rw [unchanged]
      · simp [write]
      · intro j hj eq
        have aj := cell_address (p := p) (i := j) space (by omega)
        have ak := cell_address space small
        rw [eq] at ak
        omega
    · intro a outside
      rw [unchanged a (fun i hi => outside i (by omega))]
      simp [write,outside k (by omega)]

def finish (r : Reservation) (n value : W) : Option Memory := do
  let code ← loopBody r.rest
  if value = 0 then return r.memory
  loop code r.saved value (n.toNat+1) r.memory n

theorem initialized (m : Memory) (p n value : W)
    (lo : heapStart ≤ p.toNat) (space : p.toNat + 4*(n.toNat+1) ≤ heapEnd)
    (fresh : value = 0 → ∀ i, i < n.toNat → m (cell p i) = some 0) :
    ∃ r out, reserve allocate m p n = some r ∧ finish r n value = some out ∧
      r.saved = p ∧ r.cursor.toNat = p.toNat + 4*(n.toNat+1) ∧
      out p = some n ∧ Filled r.memory out p value n.toNat ∧
      ∀ a, a ≠ p → (∀ i, i < n.toNat → a ≠ cell p i) → out a = m a := by
  obtain ⟨r,reserved,saved,rest,cursor,_,length,others,_⟩ := success m p n lo space
  have code : loopBody r.rest = some body := by rw [rest]; rfl
  have init : ∃ out, finish r n value = some out ∧ Filled r.memory out p value n.toNat := by
    by_cases zero : value = 0
    · refine ⟨r.memory,?_,?_,fun _ _ => rfl⟩
      · simp [finish,code,zero]
      · intro i inside
        rw [others _ (cell_ne space inside),fresh zero i inside,zero]
    · obtain ⟨out,run,filled⟩ := loop_correct p value n space n.toNat r.memory n length rfl (by omega)
      change value ≠ 0#32 at zero
      exact ⟨out,by simp [finish,code,zero,saved,run],filled⟩
  obtain ⟨out,done,filled⟩ := init
  refine ⟨r,out,reserved,done,saved,cursor,?_,filled,?_⟩
  · rw [filled.2 p (fun _ inside => Ne.symm (cell_ne space inside)),length]
  · intro a ne outside
    rw [filled.2 a outside,others a ne]

/-- Return the old pointer, updated cursor and initialized word memory. -/
def allocateVector (m : Memory) (p n value : W) : Option (W × W × Memory) := do
  let r ← reserve allocate m p n
  let out ← finish r n value
  return (r.saved,r.cursor,out)

/-- Read through runtime function zero, including the actual bounds guard. -/
def load (m : Memory) (p i : W) : Option W :=
  (Address.run checkedAddress m p i).bind m

theorem vector_spec (m : Memory) (p n value : W)
    (lo : heapStart ≤ p.toNat) (space : p.toNat + 4*(n.toNat+1) ≤ heapEnd)
    (fresh : value = 0 → ∀ i, i < n.toNat → m (cell p i) = some 0) :
    ∃ cursor out, allocateVector m p n value = some (p,cursor,out) ∧
      cursor.toNat = p.toNat + 4*(n.toNat+1) ∧ out p = some n ∧
      (∀ i : W, load out p i = if i.toNat < n.toNat then some value else none) ∧
      (∀ a, a ≠ p → (∀ i, i < n.toNat → a ≠ cell p i) → out a = m a) := by
  obtain ⟨r,out,alloc,done,saved,next,length,filled,other⟩ :=
    initialized m p n value lo space fresh
  refine ⟨r.cursor,out,?_,next,length,?_,other⟩
  · simp [allocateVector,alloc,done,saved]
  · intro i
    split
    · rename_i inside
      obtain ⟨addr,ok,exactAddr,_,_⟩ := Address.access out p i n length space inside
      have eq : addr = cell p i.toNat :=
        BitVec.eq_of_toNat_eq (exactAddr.trans (cell_address space inside).symm)
      rw [load,ok,eq]
      exact filled.1 i.toNat inside
    · rename_i outside
      rw [load,Address.trap out p i n length (Nat.le_of_not_gt outside)]
      rfl

theorem no_capacity (m : Memory) (p n value : W) (hi : p.toNat ≤ heapEnd)
    (noSpace : heapEnd < p.toNat + 4*(n.toNat+1)) :
    allocateVector m p n value = none := by
  simp [allocateVector,reject m p n hi noSpace]

end Sator.KernelSource.Web.Heap.Fill
