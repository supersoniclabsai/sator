import Kernel

/-!
Independent CUDA dispatch under explicit transitive summaries.
Summary construction and actual code generation remain outside this model.
-/
namespace Sator.Kernel.Cuda
open Sator.Kernel

inductive Combine where | map | sum deriving DecidableEq

structure Facts where
  takesIndex : Bool
  mutableInput : Bool
  sideEffect : Bool
  nested : Bool
  cyclic : Bool
  escaping : Bool
  dynamicStorage : Bool
  fields : Nat
  wordResult : Bool
  privateWords : Nat

def Permitted (s : Facts) (op : Combine) : Prop :=
  s.takesIndex = true ∧ s.mutableInput = false ∧ s.sideEffect = false ∧
  s.nested = false ∧ s.cyclic = false ∧ s.escaping = false ∧
  s.dynamicStorage = false ∧ 0 < s.fields ∧ s.fields ≤ 12 ∧
  s.privateWords ≤ 8192 ∧ (op = .sum → s.fields = 1 ∧ s.wordResult = true)

instance (s : Facts) (op : Combine) : Decidable (Permitted s op) := by
  unfold Permitted
  infer_instance

def admit (s : Facts) (op : Combine) : Bool := decide (Permitted s op)

theorem admitted {s : Facts} {op : Combine} (ok : admit s op) :
    Permitted s op := of_decide_eq_true ok

theorem isolated {s : Facts} {op : Combine} (ok : admit s op) :
    s.mutableInput = false ∧ s.nested = false ∧ s.escaping = false ∧
    s.dynamicStorage = false ∧ s.privateWords ≤ 8192 := by
  obtain ⟨_,a,_,b,_,c,d,_,_,e,_⟩ := admitted ok
  exact ⟨a,b,c,d,e⟩

theorem sum_shape {s : Facts} (ok : admit s .sum) :
    s.fields = 1 ∧ s.wordResult = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,shape⟩ := admitted ok
  exact shape rfl

def width (w : Nat) := w = 128 ∨ w = 256

def blocks (n w : Nat) := (n + w - 1) / w

def valid (n w b t : Nat) :=
  b < blocks n w ∧ t < w ∧ b * w + t < n

theorem grid (n w : Nat) (bound : n < 2 ^ 32) (ok : width w) :
    n + w - 1 < 2 ^ 64 ∧ blocks n w < 2 ^ 31 ∧
    (blocks n w = 0 ↔ n = 0) := by
  rcases ok with rfl | rfl <;> unfold blocks <;> omega

theorem covers {n i w : Nat} (ok : width w) (h : i < n) :
    valid n w (i / w) (i % w) ∧ i / w * w + i % w = i := by
  rcases ok with rfl | rfl <;> unfold valid blocks <;> omega

theorem disjoint {n w b t c u : Nat} (ok : width w)
    (left : valid n w b t) (right : valid n w c u)
    (same : b * w + t = c * w + u) : b = c ∧ t = u := by
  unfold valid at *
  rcases ok with rfl | rfl <;> omega

theorem padded_inactive {n w b t : Nat} (inactive : n ≤ b * w + t) :
    ¬valid n w b t := fun h => Nat.not_lt_of_le inactive h.2.2

/-- One contiguous plane per result field. -/
def address (n field lane : Nat) := field * n + lane

theorem field_lane {n f i : Nat} (hi : i < n) :
    address n f i / n = f ∧ address n f i % n = i := by
  constructor
  · rw [address, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hi),
        Nat.div_eq_of_lt hi, Nat.zero_add]
  · exact Nat.mul_add_mod_of_lt hi

theorem one_writer {n f g i j : Nat} (hi : i < n) (hj : j < n)
    (same : address n f i = address n g j) : f = g ∧ i = j := by
  have h := field_lane (f := f) hi
  rw [same, (field_lane hj).1, (field_lane hj).2] at h
  exact ⟨h.1.symm,h.2.symm⟩

theorem offset_bound {n f i fields : Nat} (hi : i < n) (hf : f < fields)
    (nc : n < 2 ^ 32) (fc : fields ≤ 12) :
    address n f i < fields * n ∧ 4 * address n f i + 3 < 2 ^ 64 := by
  have p : address n f i < (f + 1) * n := by
    rw [address, Nat.succ_mul]
    exact Nat.add_lt_add_left hi _
  have q := Nat.lt_of_lt_of_le p (Nat.mul_le_mul_right n hf)
  have r := Nat.mul_le_mul_right n fc
  omega

def publish {α : Type} (submit sync : Bool) (reports : List Bool) (payload : α) : Option α :=
  if submit ∧ sync ∧ reports.all id then some payload else none

theorem all_success {α : Type} {submit sync : Bool} {reports : List Bool} {a b : α}
    (h : publish submit sync reports a = some b) :
    submit = true ∧ sync = true ∧ (∀ flag ∈ reports, flag = true) ∧ a = b := by
  simp [publish] at h
  refine ⟨h.1.1,h.1.2.1,?_,h.2⟩
  intro flag member
  cases flag
  · exact False.elim (h.1.2.2 member)
  · rfl

theorem no_partial {α : Type} {reports : List Bool} (bad : false ∈ reports)
    (submit sync : Bool) (payload : α) : publish submit sync reports payload = none := by
  cases eq : publish submit sync reports payload with
  | none => rfl
  | some value =>
    have impossible := (all_success eq).2.2.1 false bad
    contradiction

theorem mapped {α : Type} (work : Nat → α) (chunks : List (List Nat)) (n : Nat)
    (complete : chunks.flatten = List.range n) :
    (chunks.map (List.map work)).flatten = (List.range n).map work := by
  rw [map_chunks, complete]

theorem summed (work : Nat → Word) (chunks : List (List Nat)) (n : Nat)
    (complete : chunks.flatten = List.range n) :
    total id (chunks.map (total work)) = total work (List.range n) := by
  rw [sum_chunks, complete]

theorem empty (work : Nat → Word) : total work (List.range 0) = 0 := rfl

/-! The observation boundary treats NaN payloads uniformly while retaining
the bit pattern of every other binary32 value, including both zero signs. -/

def nanBits (w : Word) : Bool := (w &&& 0x7fffffff) > 0x7f800000

def observe (w : Word) : Word := if nanBits w then 0x7fc00000 else w

theorem canonical_nan {a b : Word} (ha : nanBits a) (hb : nanBits b) :
    observe a = observe b ∧ observe a = 0x7fc00000 := by
  simp [observe, ha, hb]

theorem exact_nonnan {a : Word} (h : nanBits a = false) :
    observe a = a := by simp [observe,h]

theorem signed_zeros :
    observe 0 = 0 ∧ observe 0x80000000 = 0x80000000 ∧ observe 0 ≠ observe 0x80000000 := by
  decide

def extreme (prefer : Bool) (x y : Word) :=
  if nanBits x then y else if nanBits y || prefer then x else y

theorem first_on_tie {a b : Word} (valid : nanBits a = false) :
    extreme true a b = a := by simp [extreme, valid]

theorem ordered_partner {x y : Word} (hx : nanBits x = false) (hy : nanBits y)
    (prefer : Bool) : extreme prefer x y = x ∧ extreme prefer y x = x := by
  simp [extreme,hx,hy]

theorem observed_success {α : Type} (cpu gpu : Nat → Word)
    (n : Nat) (same : ∀ i < n, observe (cpu i) = observe (gpu i))
    (finish : List Word → α) (chunks : List (List Nat))
    (complete : chunks.flatten = List.range n) :
    finish ((List.range n).map (fun i => observe (cpu i))) =
      finish ((chunks.map (List.map (fun i => observe (gpu i)))).flatten) := by
  rw [mapped _ _ _ complete]
  apply congrArg finish
  apply List.map_congr_left
  intro i member
  exact same i (List.mem_range.mp member)

theorem stop_on_error {α β : Type} (more : α → Option β) :
    (none : Option α).bind more = none := rfl

theorem lazy_choose {α : Type} (flag : Bool) (yes no : Unit → Option α) :
    (if flag then yes else no) () = if flag then yes () else no () := by
  cases flag <;> rfl

/-! A fixed-size worker result is copied into output planes. A separate
    lane allocation can hold a larger checked private working buffer. -/

def emitRows (width : Nat) (rows : Nat → Nat → Word) (n slot : Nat) : Word :=
  if slot / n < width then rows (slot % n) (slot / n) else 0

theorem row_roundtrip (rows : Nat → Nat → Word) {i f width n : Nat}
    (inside : i < n) (column : f < width) :
    emitRows width rows n (address n f i) = rows i f := by
  obtain ⟨quot, rem⟩ := field_lane (f := f) inside
  simp [emitRows, quot, rem, column]

theorem row_bytes {i f width n : Nat} (inside : i < n) (column : f < width)
    (maxN : n < 2^32) (maxW : width ≤ 256) :
    address n f i < width * n ∧ 4 * address n f i + 3 < 2^64 := by
  have next : address n f i < (f+1)*n := by
    rw [address, Nat.succ_mul]
    exact Nat.add_lt_add_left inside _
  have index := Nat.lt_of_lt_of_le next (Nat.mul_le_mul_right n column)
  have hi := Nat.mul_le_mul_right n maxW
  omega

theorem scratch_partition {i j size slot n : Nat} (left : i < j) (right : j < n)
    (ok : slot < size) :
    i * size + slot < j * size ∧ j * size + slot < n * size := by
  constructor
  · apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right size left)
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left ok _
  · apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right size right)
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left ok _

theorem scratch_bound {n size : Nat} (lanes : n < 2^32) (fits : size ≤ 65536) :
    4*n*size < 2^64 := by
  have := Nat.mul_le_mul_left (4*n) fits
  omega

theorem swap_owned {α : Type} (x y : Buffer α) (a b : Nat) (unique : a ≠ b) :
    (b,y) ≠ (a,x) ∧ ((a,x),(b,y)).swap = ((b,y),(a,x)) ∧
    ((a,x),(b,y)).swap.swap = ((a,x),(b,y)) :=
  ⟨fun eq => unique (congrArg Prod.fst eq.symm), rfl, rfl⟩

theorem fill_into {α : Type} (old fresh : Buffer α) (size : old.size = fresh.size)
    (values : Nat → α) :
    (Buffer.mk old.size values) = (Buffer.mk fresh.size values) := by rw [size]

/-! Each lane has a private status. Only nonzero reports issue atomicMax.
    Any serialization order preserves the all-success test. -/

theorem max_zero (xs : List Nat) (seed : Nat) :
    xs.foldl max seed = 0 ↔ seed = 0 ∧ ∀ x ∈ xs, x = 0 := by
  induction xs generalizing seed with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.forall_mem_cons]
    have h : max seed x = 0 ↔ seed = 0 ∧ x = 0 := by omega
    rw [h, and_assoc]

theorem status_order {xs ys : List Nat} (perm : xs.Perm ys) :
    xs.foldl max 0 = 0 ↔ ys.foldl max 0 = 0 := by
  simp only [max_zero, true_and]
  exact ⟨fun h v m => h v (perm.mem_iff.mpr m), fun h v m => h v (perm.mem_iff.mp m)⟩

theorem atomic_nonzero (xs : List Nat) (seed : Nat) :
    (xs.filter (· != 0)).foldl max seed = xs.foldl max seed := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x _ ih => by_cases h : x = 0 <;> simp [h, ih]

abbrev Rows (n w : Nat) := Fin n → Fin w → Word

def resident {n w : Nat} (values : Rows n w) : Rows n w :=
  fun i j => emitRows w (fun a b =>
    if h : a < n ∧ b < w then values ⟨a,h.1⟩ ⟨b,h.2⟩ else 0)
    n (i.val + j.val*n)

theorem retained {n w : Nat} (values : Rows n w) :
    resident values = values := by
  funext i j
  rw [resident, Nat.add_comm]
  change emitRows w _ n (address n j.val i.val) = _
  rw [row_roundtrip _ i.isLt j.isLt]
  simp [i.isLt,j.isLt]

theorem consecutive {n w : Nat} {α : Type} (producer : Option (Rows n w))
    (consumer : Rows n w → Option α) :
    producer.bind (fun result => consumer (resident result)) = producer.bind consumer := by
  simp only [retained]

def nestedWrite (rows : Buffer (Buffer Word)) (i j : Nat) (v : Word) :=
  if i < rows.size then
    (write (rows.atIndex i) j v).bind (write rows i)
  else none

theorem nested_checked {before after : Buffer (Buffer Word)} {i j : Nat} {v : Word}
    (ok : nestedWrite before i j v = some after) :
    i < before.size ∧ j < (before.atIndex i).size ∧
    (after.atIndex i).atIndex j = v ∧
    (∀ k, k ≠ i → after.atIndex k = before.atIndex k) ∧
    (∀ k, k ≠ j → (after.atIndex i).atIndex k = (before.atIndex i).atIndex k) := by
  unfold nestedWrite at ok
  split at ok
  · obtain ⟨row, hrow, houter⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨hi,_,outer,rest⟩ := checked houter
    obtain ⟨hj,_,inner,others⟩ := checked hrow
    rw [outer]
    exact ⟨hi,hj,inner,rest,others⟩
  · contradiction

theorem charged_capacity {n words : Nat} (fits : max n 1 * words ≤ 8192) :
    n * words ≤ 8192 ∧ words ≤ 8192 ∧ (n = 0 → ∀ i : Nat, ¬ i < n) := by
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul_right words (Nat.le_max_left _ _)) fits
  constructor
  · have := Nat.mul_le_mul_right words (Nat.le_max_right n 1)
    omega
  · omega

def expansion (weights : List Nat) :=
  weights.foldl (fun cost w => min 4097 (cost + w)) 1

theorem inline_cutoff (weights : List Nat) :
    expansion weights ≤ 4096 ↔ 1 + weights.sum ≤ 4096 := by
  have capped (initial : Nat) (bound : initial ≤ 4097) :
      weights.foldl (fun cost w => min 4097 (cost+w)) initial =
        min 4097 (initial+weights.sum) := by
    induction weights generalizing initial with
    | nil => simp [Nat.min_eq_right bound]
    | cons x xs ih =>
      rw [List.foldl_cons, List.sum_cons, ih _ (Nat.min_le_left _ _)]
      omega
  unfold expansion
  rw [capped 1 (by decide)]
  omega

#print axioms isolated
#print axioms sum_shape
#print axioms grid
#print axioms covers
#print axioms disjoint
#print axioms one_writer
#print axioms offset_bound
#print axioms all_success
#print axioms no_partial
#print axioms mapped
#print axioms summed
#print axioms empty
#print axioms canonical_nan
#print axioms exact_nonnan
#print axioms signed_zeros
#print axioms first_on_tie
#print axioms ordered_partner
#print axioms observed_success
#print axioms stop_on_error
#print axioms lazy_choose
#print axioms row_roundtrip
#print axioms row_bytes
#print axioms scratch_partition
#print axioms scratch_bound
#print axioms swap_owned
#print axioms fill_into
#print axioms max_zero
#print axioms status_order
#print axioms atomic_nonzero
#print axioms retained
#print axioms consecutive
#print axioms nested_checked
#print axioms charged_capacity
#print axioms inline_cutoff
end Sator.Kernel.Cuda
