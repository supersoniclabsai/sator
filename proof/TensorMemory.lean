import Tensor

/-! A concrete execution plan uses element offsets, never byte addresses.
    Check each read against complete, already materialized blocks. -/
namespace Sator.TensorMemory
open Tensor

structure Block where
  base : Nat
  dims : Shape
  deriving DecidableEq

instance : Inhabited Block := ⟨⟨0, ⟨0,0⟩⟩⟩

def Block.stop (b : Block) := b.base + b.dims.area

inductive Binary where | add | sub | mul
  deriving DecidableEq

inductive Action where
  | copy (a : Block)
  | relu (a : Block)
  | trans (a : Block)
  | rows (a : Block)
  | cols (a : Block)
  | zip (op : Binary) (a b : Block)
  | gemm (a b : Block) (bias : Option Block) (relu : Bool)
  deriving DecidableEq

def Action.inputs : Action → List Block
  | .copy x | .relu x | .trans x | .rows x | .cols x => [x]
  | .zip _ x y => [x, y]
  | .gemm a b bias _ => a :: b :: bias.toList

structure Step where
  dst : Block
  op : Action
  deriving DecidableEq

structure Plan where
  wide : Bool
  inputs : List Block
  steps : List Step
  deriving DecidableEq

def width (wide : Bool) : Nat := if wide then 8 else 4
def cells (xs : List Block) := (xs.map fun b => b.dims.area).sum
def Plan.output (p : Plan) := (p.steps.getLast?.map Step.dst).getD default
def Plan.capacity (p : Plan) := p.output.stop
def Plan.bytes (p : Plan) := width p.wide * p.capacity
def Plan.pages (p : Plan) := (p.bytes + 65535) / 65536

def legal (s : Shape) : Action → Bool
  | .copy a | .relu a => decide (s = a.dims)
  | .trans a => decide (s = ⟨a.dims.cols, a.dims.rows⟩)
  | .rows a => decide (s = ⟨1, a.dims.cols⟩)
  | .cols a => decide (s = ⟨a.dims.rows, 1⟩)
  | .zip _ a b => decide (broadcast a.dims b.dims = some s)
  | .gemm a b c _ =>
      decide (matmul a.dims b.dims = some s) &&
      c.all (fun d => decide (broadcast s d.dims = some s))

def broadcastIndex (s : Shape) (i j : Nat) := s.index (axis s.rows i) (axis s.cols j)

def Reads (s : Shape) (op : Action) : Prop :=
  ∀ i j, s.inside i j →
    match op with
    | .copy a | .relu a => a.dims.index i j < a.dims.area
    | .trans a => a.dims.index j i < a.dims.area
    | .rows a => ∀ k, k < a.dims.rows → a.dims.index k j < a.dims.area
    | .cols a => ∀ k, k < a.dims.cols → a.dims.index i k < a.dims.area
    | .zip _ a b =>
      broadcastIndex a.dims i j < a.dims.area ∧ broadcastIndex b.dims i j < b.dims.area
    | .gemm a b bias _ =>
      (∀ k, k < a.dims.cols →
        a.dims.index i k < a.dims.area ∧ b.dims.index k j < b.dims.area) ∧
      ∀ c ∈ bias, broadcastIndex c.dims i j < c.dims.area

theorem reads_bounded {s : Shape} {op : Action} (typed : legal s op)
    (args : ∀ b ∈ op.inputs, Valid b.dims) : Reads s op := by
  intro i j inside
  cases op with
  | copy a | relu a =>
    simp only [legal, decide_eq_true_eq] at typed
    subst s
    exact index_bound inside
  | trans a =>
    simp only [legal, decide_eq_true_eq] at typed
    subst s
    exact transpose_read a.dims inside
  | rows a =>
    simp only [legal, decide_eq_true_eq] at typed
    subst s
    exact fun _ h => sum_rows_read a.dims inside h
  | cols a =>
    simp only [legal, decide_eq_true_eq] at typed
    subst s
    exact fun _ h => sum_cols_read a.dims inside h
  | zip _ a b =>
    simp only [legal, decide_eq_true_eq] at typed
    exact (broadcast_reads (args a (by simp [Action.inputs]))
      (args b (by simp [Action.inputs])) typed inside).2
  | gemm a b c act =>
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at typed
    have product := matmul_spec typed.1
    constructor
    · intro k h
      obtain ⟨l,r⟩ := product.2.2.2 i j k inside h
      exact ⟨index_bound l, index_bound r⟩
    · intro z hz
      cases c with
      | none => contradiction
      | some z' =>
        have eq : z = z' := Option.some.inj hz.symm
        subst z
        have ok : broadcast s z'.dims = some s := of_decide_eq_true typed.2
        exact (broadcast_reads product.1 (args z' (by simp [Action.inputs])) ok inside).2.2

def Known (seen : List Block) (atEnd : Nat) : Prop :=
  ∀ b ∈ seen, Valid b.dims ∧ b.stop ≤ atEnd

def packed : Nat → List Block → Bool
  | _, [] => true
  | atEnd, b :: rest =>
    decide (b.base = atEnd ∧ Valid b.dims) && packed b.stop rest

theorem packed_valid {pos : Nat} {xs : List Block} (h : packed pos xs) :
    Known xs (pos + cells xs) := by
  induction xs generalizing pos with
  | nil => simp [Known]
  | cons b bs ih =>
    simp only [packed, Bool.and_eq_true, decide_eq_true_eq] at h
    have total : pos + cells (b :: bs) = b.stop + cells bs := by
      simp [cells, Block.stop, h.1.1, Nat.add_assoc]
    rw [total]
    intro x occurs
    rcases List.mem_cons.mp occurs with eq | mem
    · subst x
      exact ⟨h.1.2, Nat.le_add_right ..⟩
    · exact ih h.2 x mem

def checkSteps (cap : Nat) : List Block → Nat → List Step → Bool
  | _, pos, [] => decide (pos = cap)
  | seen, pos, g :: gs =>
    decide (g.dst.base = pos ∧ Valid g.dst.dims ∧ g.dst.stop ≤ cap) &&
    g.op.inputs.all (fun b => decide (b ∈ seen)) &&
    legal g.dst.dims g.op && checkSteps cap (g.dst :: seen) g.dst.stop gs

inductive Safe (cap : Nat) : List Block → Nat → List Step → Prop where
  | done {seen} : Safe cap seen cap []
  | next {g : Step} {gs seen pos}
      (start : g.dst.base = pos)
      (room : Valid g.dst.dims ∧ g.dst.stop ≤ cap)
      (ready : ∀ b ∈ g.op.inputs, b ∈ seen ∧ Valid b.dims ∧ b.stop ≤ pos)
      (within : Reads g.dst.dims g.op)
      (tail : Safe cap (g.dst :: seen) g.dst.stop gs) :
      Safe cap seen pos (g :: gs)

theorem checked_steps {cap pos : Nat} {seen : List Block} {gs : List Step}
    (known : Known seen pos) (h : checkSteps cap seen pos gs) :
    Safe cap seen pos gs := by
  induction gs generalizing pos seen with
  | nil =>
    simp only [checkSteps, decide_eq_true_eq] at h
    rw [h]
    exact .done
  | cons g gs ih =>
    simp only [checkSteps, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨start, valid, room⟩, present⟩, typed⟩, tail⟩ := h
    have more : Known (g.dst :: seen) g.dst.stop := by
      intro x belongs
      rcases List.mem_cons.mp belongs with eq | old
      · subst x
        exact ⟨valid,Nat.le_refl _⟩
      · have after : pos ≤ g.dst.stop := by rw [Block.stop, start]; omega
        exact ⟨(known x old).1, Nat.le_trans (known x old).2 after⟩
    exact .next start ⟨valid, room⟩ (fun b mem => ⟨present b mem, known b (present b mem)⟩)
      (reads_bounded typed fun b mem => (known b (present b mem)).1) (ih more tail)

def check (p : Plan) : Bool :=
  decide (0 < p.inputs.length ∧ p.inputs.length ≤ 4096 ∧
          0 < p.steps.length ∧ p.steps.length ≤ 4096 ∧
          p.output.base - cells p.inputs ≤ 2^26 ∧ p.bytes ≤ 2^32) &&
  packed 0 p.inputs &&
  checkSteps p.capacity p.inputs (cells p.inputs) p.steps

structure Certified (p : Plan) : Prop where
  live : 0 < p.inputs.length ∧ 0 < p.steps.length
  budget : p.output.base - cells p.inputs ≤ 2^26 ∧ p.bytes ≤ 2^32
  pages : p.bytes ≤ p.pages * 65536 ∧ p.pages ≤ 65536
  inputs : Known p.inputs (cells p.inputs)
  stages : Safe p.capacity p.inputs (cells p.inputs) p.steps

theorem sound {p : Plan} (h : check p) : Certified p := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨positive,_,stages,_,work,bytes⟩, tightly⟩, tape⟩ := h
  have known := packed_valid tightly
  rw [Nat.zero_add] at known
  exact ⟨⟨positive,stages⟩,⟨work,bytes⟩,by unfold Plan.pages; omega,known,checked_steps known tape⟩

/-- The dynamic part and the immediate in a Wasm memory instruction add
    without wrapping, including the final byte of the last valid word. -/
theorem address {p : Plan} (cert : Certified p) {b : Block} {j : Nat}
    (range : b.stop ≤ p.capacity) (live : j < b.dims.area) :
    let w := width p.wide
    w*b.base ≤ w*b.base + w*j ∧
    w*b.base + w*j + w ≤ p.pages * 65536 ∧
    w*b.base + w*j + w ≤ 2^32 := by
  have bound := cert.budget.2
  have memory := cert.pages.1
  dsimp only [Plan.bytes, width] at bound memory ⊢
  unfold Block.stop at range
  cases h : p.wide <;> simp [h] at bound memory ⊢ <;> omega

theorem exclusive {a b : Block} (prior : a.stop ≤ b.base)
    {i j : Nat} (inside : i < a.dims.area) (wide : Bool) :
    width wide * a.base + width wide * i + width wide ≤
    width wide * b.base + width wide * j := by
  unfold Block.stop at prior
  unfold width
  split <;> omega

/-- Reading a word requires both a declared source and a finite index. -/
abbrev View (α : Type) (op : Action) :=
  (b : Block) → b ∈ op.inputs → Fin b.dims.area → α

abbrev Kernel (α : Type) :=
  (g : Step) → View α g.op → Fin g.dst.dims.area → α

def arguments (mem : Nat → α) (op : Action) : View α op :=
  fun b _ i => mem (b.base + i.val)

def write (f : Kernel α) (g : Step) (mem : Nat → α) (p : Nat) : α :=
  if h : g.dst.base ≤ p ∧ p < g.dst.stop then
    f g (arguments mem g.op) ⟨p - g.dst.base, by unfold Block.stop at h; omega⟩
  else mem p

def execute (f : Kernel α) (steps : List Step) (mem : Nat → α) : Nat → α :=
  steps.foldl (fun m g => write f g m) mem

def Agree (n : Nat) (a b : Nat → α) := ∀ p, p < n → a p = b p

theorem unchanged {cap pos seen gs} (safe : Safe cap seen pos gs)
    (f : Kernel α) (mem : Nat → α) : Agree pos (execute f gs mem) mem := by
  induction safe generalizing mem with
  | done => intro p _; rfl
  | @next g gs known pos start room ready within tail ih =>
    intro p hp
    have before : p < g.dst.base := by omega
    change execute f gs (write f g mem) p = _
    rw [ih _ p (by unfold Block.stop; omega)]
    simp [write, Nat.not_le.mpr before]

theorem initialized {cap pos seen gs} (safe : Safe cap seen pos gs)
    (f : Kernel α) (a b : Nat → α) (same : Agree pos a b) :
    Agree cap (execute f gs a) (execute f gs b) := by
  induction safe generalizing a b with
  | done => exact same
  | @next g gs known pos start room ready within tail ih =>
    apply ih (write f g a) (write f g b)
    have views : arguments a g.op = arguments b g.op := by
      funext x h i
      have earlier := (ready x h).2.2
      unfold Block.stop at earlier
      exact same _ (by have := i.isLt; omega)
    intro i live
    unfold write
    rw [views]
    split
    · rfl
    · exact same _ (by omega)

def invoke (f : Kernel α) (p : Plan) (count : Nat) (mem : Nat → α) :
    Option Nat × (Nat → α) :=
  if count = width p.wide * cells p.inputs then
    (some (width p.wide * p.output.base), execute f p.steps mem)
  else (none, mem)

theorem trap {count : Nat} {p : Plan}
    (bad : count ≠ width p.wide * cells p.inputs) (f : Kernel α) (mem : Nat → α) :
    invoke f p count mem = (none,mem) := by simp [invoke, bad]

theorem reuse {p : Plan} (checked : Certified p) (f : Kernel α) (a b : Nat → α)
    (same : Agree (cells p.inputs) a b) :
    let count := width p.wide * cells p.inputs
    Agree (cells p.inputs) (invoke f p count a).2 a ∧
    Agree p.capacity (invoke f p count a).2 (invoke f p count b).2 := by
  simp only [invoke, ↓reduceIte]
  exact ⟨unchanged checked.stages f a, initialized checked.stages f a b same⟩

/-- A complete stripe and the clipped tail partition the output columns. -/
def bulk (n : Nat) := n / 4 * 4

theorem column {j n : Nat} (live : j < n) :
    (j < bulk n ∧ j / 4 * 4 + j % 4 = j ∧ j / 4 * 4 + 3 < n ∧
      ∀ group lane : Nat, lane < 4 → group * 4 + lane = j → group = j / 4 ∧ lane = j % 4) ∨
    (bulk n ≤ j ∧ j - bulk n < n % 4 ∧ n % 4 < 4) := by
  unfold bulk
  by_cases h : j < n / 4 * 4
  · left
    refine ⟨h,by omega,by omega,?_⟩
    intro group lane hl eq
    omega
  · right; omega

theorem column_live {n j d : Nat} (start : j % 4 = 0) (within : j < bulk n)
    (lane : d < 4) : j + d < n ∧ j + d < bulk n := by
  unfold bulk at *
  omega

/-- Four accumulators share the left load. No algebraic laws are
    required of the update, even for floating-point inputs. -/
theorem lane_order (step : Nat → α → Nat → α) (initial : α)
    (ks : List Nat) (lane : Fin 4) :
    (ks.foldl (fun (totals : Fin 4 → α) k i => step i.val (totals i) k)
      (fun _ => initial)) lane = ks.foldl (step lane.val) initial := by
  have all (xs : List Nat) (a : Fin 4 → α) :
      (xs.foldl (fun (v : Fin 4 → α) k i => step i.val (v i) k) a) lane =
      xs.foldl (step lane.val) (a lane) := by
    induction xs generalizing a with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldl_cons, ih]
  exact all ks (fun _ => initial)

end Sator.TensorMemory

#print axioms Sator.TensorMemory.sound
#print axioms Sator.TensorMemory.address
#print axioms Sator.TensorMemory.exclusive
#print axioms Sator.TensorMemory.reuse
#print axioms Sator.TensorMemory.trap
#print axioms Sator.TensorMemory.column
#print axioms Sator.TensorMemory.lane_order
