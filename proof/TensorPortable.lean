import TensorNative
import TensorProgram
import TensorWasm

/-!
The comparison uses one checked memory plan. CPU scalar products, CUDA
tiles and Wasm stripes are different evaluation schedules. The arithmetic
premises are the existing Strict laws for every engine relative to the
same abstract specification of zero, add, subtract, multiply and ReLU.
For IEEE execution the specification must supply nearest-even rounding
after each operation, gradual underflow and the agreed zero and ReLU
semantics. The laws allow distinct NaN payloads between operations.
Neither IEEE conformance nor execution of generated instructions is
derived here. Device publication assumes a successful driver transaction.
-/
namespace Sator.TensorPortable
open Tensor TensorMemory TensorProgram

/-! The same complete input frame fits each interface. -/

theorem octets (w x : Nat) :
    (little w x).map Fin.val = TensorNative.octets w x := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [little, TensorNative.octets, ih]

theorem host_bytes (w : Nat) (xs : List (BitVec (8*w))) :
    (block w xs).map Fin.val = TensorNative.stream xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (little w x.toNat ++ block w xs).map Fin.val =
      TensorNative.writeWord x ++ TensorNative.stream xs
    rw [List.map_append, octets, ih]
    rfl

theorem packed_bytes (w : Nat) (xs : List (List (BitVec (8*w)))) :
    (xs.map (block w)).flatten = block w xs.flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.flatten_cons, ih]; simp [block]

def sizes (p : Plan) := p.inputs.map (fun b => b.dims.area)

theorem input_frame {w : Nat} (p : Plan) (format : width p.wide = w)
    (args : List (List (BitVec (8*w)))) (dims : args.map List.length = sizes p) :
    let data := block w args.flatten
    frame ((sizes p).map (· * w)) data = some (args.map (block w)) ∧
    TensorNative.read w (sizes p) (data.map Fin.val) = some args ∧
    data.length = width p.wide * cells p.inputs := by
  have gpu := matrices w args
  rw [packed_bytes] at gpu
  refine ⟨?_,?_,?_⟩
  · rw [← dims, List.map_map]; exact gpu
  · rw [host_bytes, ← dims, TensorNative.message]
  · rw [block_length, List.length_flatten, dims, format, Nat.mul_comm]
    rfl

theorem wrong_frame {α : Type} (p : Plan) (raw : List Byte) (f : Kernel α)
    (memory : Nat → α) (bad : raw.length ≠ width p.wide * cells p.inputs) :
    let w := width p.wide
    frame ((sizes p).map (· * w)) raw = none ∧
    TensorNative.read w (sizes p) (raw.map Fin.val) = none ∧
    invoke f p raw.length memory = (none, memory) := by
  have scaled (xs : List Nat) (w : Nat) : (xs.map (· * w)).sum = xs.sum*w := by
    induction xs with
    | nil => simp
    | cons _ _ ih => simp [ih, Nat.add_mul]
  exact ⟨wrong_length (by rw [scaled, Nat.mul_comm]; exact bad),
    TensorNative.length_error (by rw [List.length_map, Nat.mul_comm]; exact bad),
    trap bad f memory⟩

theorem canonical32 {x : TensorBytes.Word} (nan : TensorBytes.IsNaN x) :
    TensorWasm.canonical false =
      0x43 :: (little 4 (TensorBytes.normalize x).toNat).map Fin.val := by
  rw [nan32 nan]
  rfl

theorem canonical64 {x : Binary64.Bits} (nan : Binary64.isNaN x) :
    TensorWasm.canonical true =
      0x44 :: (little 8 (Tensor64.publish x).toNat).map Fin.val := by
  rw [nan64 nan]
  rfl

/-! Each complete Wasm stripe uses a common left value and four distinct
accumulators. The clipped tail computes one ordinary product at a time. -/

variable {α : Type}

def striped (ops : Arithmetic α) (k n : Nat) (a b : Matrix α) : Matrix α :=
  fun i j =>
    if j < bulk n then
      let base := j / 4 * 4
      let values := (List.range k).foldl
        (fun (total : Fin 4 → α) t lane =>
          ops.add (total lane) (ops.mul (a i t) (b t (base + lane.val))))
        (fun _ => ops.zero)
      values ⟨j % 4, Nat.mod_lt _ (by decide)⟩
    else product ops k a b i j

theorem stripe_exact (ops : Arithmetic α) (k n : Nat) (a b : Matrix α) :
    striped ops k n a b = product ops k a b := by
  funext i j
  unfold striped
  split
  · have h := lane_order (fun d => dotStep ops a b i (j/4*4+d)) ops.zero
      (List.range k) ⟨j%4, Nat.mod_lt _ (by decide)⟩
    rw [show j/4*4 + (⟨j%4,Nat.mod_lt _ (by decide)⟩ : Fin 4).val = j from
      Nat.div_add_mod' j 4] at h
    exact h
  · rfl

/-- A single checked stage is an expression over its own ordered inputs.
The environment binds operand positions, including shared and repeated reads. -/
def term : Action → TensorBytes.Expr
  | .copy _ => .input 0
  | .relu _ => .relu (.input 0)
  | .trans _ => .transpose (.input 0)
  | .rows x => .sum true x.dims.rows (.input 0)
  | .cols x => .sum false x.dims.cols (.input 0)
  | .zip op a b =>
    let f := match op with
      | .add => TensorBytes.Binary.add
      | .sub => .sub
      | .mul => .mul
    .zip f a.dims b.dims (.input 0) (.input 1)
  | .gemm a _ none act => .matmul a.dims.cols act (.input 0) (.input 1)
  | .gemm a _ (some c) act =>
    .affine a.dims.cols act c.dims (.input 0) (.input 1) (.input 2)

/-- Replace only matrix products by the striped implementation. The
epilogue is after the final active term, including on a scalar tail. -/
def wasm (ops : Arithmetic α) (env : Nat → Matrix α) (op : Action)
    (n : Nat) (scalar : Matrix α) : Matrix α :=
  match op with
  | .gemm a _ bias act =>
    let bias := bias.map fun c => (c.dims, env 2)
    fun i j => finish ops bias act i j (striped ops a.dims.cols n (env 0) (env 1) i j)
  | _ => scalar

inductive Mode where | cpu | cuda | wasm

def stage (mode : Mode) (ops : Arithmetic α) (env : Nat → Matrix α) (g : Step)
    (eval : Bool → TensorBytes.Expr → Matrix α) : Matrix α :=
  match mode with
  | .cpu => eval false (term g.op)
  | .cuda => eval true (term g.op)
  | .wasm => wasm ops env g.op g.dst.dims.cols (eval false (term g.op))

def tiled : Mode → Bool
  | .cuda => true
  | _ => false

def stage32 (mode : Mode) (e : TensorBytes.Engine) (g : Step) (env : TensorBytes.Inputs) :=
  stage mode e.toArithmetic env g (fun tile => TensorBytes.eval tile e env)

def stage64 (mode : Mode) (e : Tensor64.Engine) (g : Step) (env : Nat → Tensor64.Grid) :=
  stage mode e.toArithmetic env g (fun tile => Tensor64.eval tile e env)

theorem schedule32 (mode : Mode) (e : TensorBytes.Engine) (g : Step) (env : TensorBytes.Inputs) :
    stage32 mode e g env = TensorBytes.eval (tiled mode) e env (term g.op) := by
  cases mode with
  | cpu | cuda => rfl
  | wasm =>
    unfold stage32 stage
    cases g.op with
    | gemm a b c act =>
      cases c <;> simp [wasm, term, TensorBytes.eval, TensorBytes.gemm, tiled, stripe_exact]
    | _ => rfl

theorem schedule64 (mode : Mode) (e : Tensor64.Engine) (g : Step) (env : Nat → Tensor64.Grid) :
    stage64 mode e g env = Tensor64.eval (tiled mode) e env (term g.op) := by
  cases mode with
  | cpu | cuda => rfl
  | wasm =>
    unfold stage64 stage
    cases g.op with
    | gemm a b c act =>
      cases c <;> simp [wasm, term, Tensor64.eval, Tensor64.gemm, tiled, stripe_exact]
    | _ => rfl

/-! Agreement for a single stage exposed as an output. -/
def result (s : Shape) (publish : α → α) (values : Matrix α) : List α :=
  (List.range s.area).map fun n => publish (values (n/s.cols) (n%s.cols))

theorem stage_bytes32 {spec cpu gpu web : TensorBytes.Engine}
    (hc : TensorBytes.Strict spec cpu) (hg : TensorBytes.Strict spec gpu)
    (hw : TensorBytes.Strict spec web) (g : Step) (env : TensorBytes.Inputs) :
    let host := TensorNative.stream (w := 4)
      (result g.dst.dims TensorBytes.normalize (stage32 .cpu cpu g env))
    let device := block 4 (result g.dst.dims TensorBytes.normalize (stage32 .cuda gpu g env))
    let browser := block 4 (result g.dst.dims TensorBytes.normalize (stage32 .wasm web g env))
    device.map Fin.val = host ∧ browser = device ∧ browser.length = g.dst.dims.area*4 := by
  obtain ⟨cpuEq,n⟩ := raw32 hc hg g.dst.dims env (term g.op)
  have webEq := (raw32 hw hg g.dst.dims env (term g.op)).1
  simp only [schedule32, tiled]
  exact ⟨(congrArg (List.map Fin.val) cpuEq).trans (host_bytes _ _), webEq.symm,
    congrArg List.length webEq.symm |>.trans n⟩

theorem stage_bytes64 {spec cpu gpu web : Tensor64.Engine}
    (hc : Tensor64.Strict spec cpu) (hg : Tensor64.Strict spec gpu)
    (hw : Tensor64.Strict spec web) (g : Step) (env : Nat → Tensor64.Grid) :
    let host := TensorNative.stream (w := 8)
      (result g.dst.dims Tensor64.publish (stage64 .cpu cpu g env))
    let device := block 8 (result g.dst.dims Tensor64.publish (stage64 .cuda gpu g env))
    let browser := block 8 (result g.dst.dims Tensor64.publish (stage64 .wasm web g env))
    device.map Fin.val = host ∧ browser = device ∧ browser.length = g.dst.dims.area*8 := by
  obtain ⟨cpuEq,n⟩ := raw64 hc hg g.dst.dims env (term g.op)
  have webEq := (raw64 hw hg g.dst.dims env (term g.op)).1
  simp only [schedule64, tiled]
  exact ⟨(congrArg (List.map Fin.val) cpuEq).trans (host_bytes _ _), webEq.symm,
    congrArg List.length webEq.symm |>.trans n⟩

/-! A complete plan may retain different NaN payloads in its workspace.
Each new stage must respect agreement modulo the observation function. -/
abbrev Stage (α : Type) := Step → (Nat → Matrix α) → Matrix α

def Respects (norm : α → α) (f g : Stage α) : Prop :=
  ∀ step a b, (∀ n i j, norm (a n i j) = norm (b n i j)) →
    ∀ i j, norm (f step a i j) = norm (g step b i j)

open TensorBytes in
theorem inputs32 {spec left right : Engine}
    (hl : Strict spec left) (hr : Strict spec right)
    {a b : Inputs} (same : ∀ n, Related (a n) (b n))
    (tl tr : Bool) (e : Expr) :
    Related (eval tl left a e) (eval tr right b e) := by
  induction e with
  | input n => exact same n
  | zip op sa sb _ _ ha hb =>
    intro i j
    exact binary_same hl hr op (ha _ _) (hb _ _)
  | transpose _ h => exact fun i j => h j i
  | relu _ h => exact fun i j => relu_same hl hr (h i j)
  | sum rows n _ h => exact sum_same hl hr h rows n
  | matmul k act _ _ ha hb => exact gemm_same hl hr ha hb .absent tl tr k act
  | affine k act s _ _ _ ha hb hc => exact gemm_same hl hr ha hb (.values s hc) tl tr k act

theorem respects32 {spec left right : TensorBytes.Engine}
    (hl : TensorBytes.Strict spec left) (hr : TensorBytes.Strict spec right) (l r : Mode) :
    Respects TensorBytes.normalize (stage32 l left) (stage32 r right) := by
  intro g x y h i j
  rw [schedule32, schedule32]
  exact inputs32 hl hr h _ _ _ i j

theorem respects64 {spec left right : Tensor64.Engine}
    (hl : Tensor64.Strict spec left) (hr : Tensor64.Strict spec right) (l r : Mode) :
    Respects Tensor64.publish (stage64 l left) (stage64 r right) := by
  intro g x y h i j
  have inputs : (fun n => Tensor64.canon (x n)) = (fun n => Tensor64.canon (y n)) := by
    funext n u v
    simpa only [Tensor64.canon, Tensor64.publish_eq] using h n u v
  have lhs := Tensor64.eval_eq hl (tiled l) x (term g.op)
  have rhs := Tensor64.eval_eq hr (tiled r) y (term g.op)
  rw [inputs] at lhs
  rw [schedule64, schedule64, Tensor64.publish_eq, Tensor64.publish_eq]
  exact congrFun (congrFun (lhs.trans rhs.symm) i) j

/-- For each local input number use its declared block. Out-of-domain
indices are totalized to make matrices functions. Checked reads are in
bounds by TensorMemory.reads_bounded. -/
def operands (zero : α) {op : Action} (view : View α op) : Nat → Matrix α :=
  fun arg i j =>
    if h : arg < op.inputs.length then
      let b := op.inputs[arg]
      if live : i < b.dims.rows ∧ j < b.dims.cols then
        view b (List.getElem_mem h) ⟨b.dims.index i j, index_bound live⟩
      else zero
    else zero

def observed (norm : α → α) (n : Nat) (a b : Nat → α) :=
  ∀ i, i < n → norm (a i) = norm (b i)

theorem operand_reads {op : Action} {pos : Nat}
    (prior : ∀ b ∈ op.inputs, b.stop ≤ pos)
    (zero : α) {norm : α → α} {a b : Nat → α} (same : observed norm pos a b) :
    ∀ n i j, norm (operands zero (arguments a op) n i j) =
      norm (operands zero (arguments b op) n i j) := by
  intro n i j
  unfold operands
  split
  · rename_i arg
    have bound := prior _ (List.getElem_mem arg)
    dsimp only
    split
    · rename_i inside
      have ok := index_bound (s := op.inputs[n].dims) (i := i) (j := j) inside
      unfold Block.stop at bound
      exact same _ (by omega)
    · rfl
  · rfl

def kernel (zero : α) (f : Stage α) : Kernel α :=
  fun g view p => f g (operands zero view) (p.val/g.dst.dims.cols) (p.val%g.dst.dims.cols)

theorem composed {cap pos seen steps} (ok : Safe cap seen pos steps)
    (zero : α) {norm : α → α} {f g : Stage α} (laws : Respects norm f g)
    {a b : Nat → α} (same : observed norm pos a b) :
    observed norm cap (execute (kernel zero f) steps a) (execute (kernel zero g) steps b) := by
  induction ok generalizing a b with
  | done => exact same
  | @next step steps known pos start room ready within tail ih =>
    apply ih (a := write (kernel zero f) step a) (b := write (kernel zero g) step b)
    intro i valid
    unfold write
    split
    · exact laws step _ _ (operand_reads (op := step.op)
        (fun x hx => (ready x hx).2.2) zero same) _ _
    · exact same _ (by omega)

/-! Apply normalization on the final stores only. The proof tracks
equality after observation on every live prefix, then removes that
qualification for the actual words read from the output block. -/
def publish (p : Plan) (norm : α → α) (f : Stage α) : Stage α :=
  fun step env i j =>
    let x := f step env i j
    if step.dst = p.output then norm x else x

theorem publishes (p : Plan) {norm : α → α} {f g : Stage α} (law : Respects norm f g) :
    Respects norm (publish p norm f) (publish p norm g) := by
  intro step x y same i j
  have h := law step _ _ same i j
  unfold publish
  dsimp only
  split
  · exact congrArg norm h
  · exact h

def install (args : List (List α)) (old : Nat → α) (i : Nat) :=
  if h : i < args.flatten.length then args.flatten[i] else old i

theorem installed {p : Plan} {args : List (List α)}
    (dims : args.map List.length = sizes p) (old other : Nat → α) :
    Agree (cells p.inputs) (install args old) (install args other) := by
  have n : args.flatten.length = cells p.inputs := by
    rw [List.length_flatten, dims]; rfl
  intro i live
  simp only [install, dite_eq_left (show i < args.flatten.length by omega)]

def extract (b : Block) (m : Nat → α) :=
  (List.range b.dims.area).map fun i => m (b.base+i)

def executePlan (p : Plan) (zero : α) (norm : α → α) (f : Stage α)
    (args : List (List α)) (old : Nat → α) :=
  execute (kernel zero (publish p norm f)) p.steps (install args old)

/-- The last store always uses the output normalization. -/
theorem visible {p : Plan} (cert : Certified p) (zero : α) {norm : α → α}
    (idempotent : ∀ x, norm (norm x) = norm x)
    (f : Stage α) (args : List (List α)) (old : Nat → α) {i : Nat}
    (live : i < p.output.dims.area) :
    let x := executePlan p zero norm f args old (p.output.base+i)
    norm x = x := by
  have ne := List.ne_nil_of_length_pos cert.live.2
  let g := p.steps.getLast ne
  have endStep : p.steps.getLast? = some g := List.getLast?_eq_some_getLast ne
  have output : p.output = g.dst := by simp [Plan.output, endStep]
  obtain ⟨before, list⟩ := List.getLast?_eq_some_iff.mp endStep
  have place : g.dst.base ≤ p.output.base+i ∧ p.output.base+i < g.dst.stop := by
    simp [← output, Block.stop, live]
  simp only [executePlan, execute, list, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [write, dite_eq_left place]
  simp only [kernel, publish, output.symm, ite_true, idempotent]

theorem equal_blocks {p : Plan} (cert : Certified p) (zero : α) {norm : α → α}
    (idempotent : ∀ x, norm (norm x) = norm x)
    {f g : Stage α} (law : Respects norm f g)
    {args : List (List α)} (dims : args.map List.length = sizes p)
    (a b : Nat → α) :
    extract p.output (executePlan p zero norm f args a) =
    extract p.output (executePlan p zero norm g args b) := by
  have initial := installed dims a b
  have matchAll := composed cert.stages zero (publishes p law)
    (a := install args a) (b := install args b)
    (fun i h => congrArg norm (initial i h))
  apply List.map_congr_left
  intro i point
  have hi := List.mem_range.mp point
  rw [← visible cert zero idempotent f args a hi,
    ← visible cert zero idempotent g args b hi]
  exact matchAll _ (by unfold Plan.capacity Block.stop; omega)

abbrev Words (w : Nat) := List (List (BitVec (8*w)))
def outputs {w : Nat} (p : Plan) (norm : BitVec (8*w) → BitVec (8*w))
    (f : Stage (BitVec (8*w))) (old : Nat → BitVec (8*w))
    (args : Words w) :=
  extract p.output (executePlan p 0 norm f args old)

def cpuRequest {w : Nat} (p : Plan) (norm : BitVec (8*w) → BitVec (8*w))
    (cpu : Stage (BitVec (8*w))) (old : Nat → BitVec (8*w)) (data : List Byte) :=
  TensorNative.response w (sizes p) (data.map Fin.val)
    (fun args => some (outputs p norm cpu old args))

/-- Model a successful device invocation, including synchronization, copy,
and cleanup. The driver model separately rules out publication on failure. -/
def deviceRequest {w : Nat} (p : Plan) (norm : BitVec (8*w) → BitVec (8*w))
    (gpu : Stage (BitVec (8*w))) (old : Nat → BitVec (8*w)) (data : List Byte) :=
  request true ((sizes p).map (· * w)) data
    (fun chunks => (TensorNative.read w (sizes p) (chunks.flatten.map Fin.val)).map
      (outputs p norm gpu old))
    true true (fun _ => true) TensorDriver.obtainOrder.length
    (fun words => some (block w words))

theorem device_success {w : Nat} {p : Plan} (format : width p.wide = w)
    {args : Words w} (dims : args.map List.length = sizes p)
    (norm : BitVec (8*w) → BitVec (8*w)) (gpu : Stage (BitVec (8*w)))
    (old : Nat → BitVec (8*w)) :
    deviceRequest p norm gpu old (block w args.flatten) =
      some (block w (outputs p norm gpu old args)) := by
  obtain ⟨framed, read, _⟩ := input_frame p format args dims
  refine (request_iff ..).mpr ⟨rfl, args.map (block w), (frame_iff ..).mp framed,
    outputs p norm gpu old args, ⟨?_, ⟨rfl, rfl⟩, fun _ _ => rfl⟩, rfl⟩
  rw [packed_bytes, read]
  rfl

theorem host_success {w : Nat} {p : Plan} (format : width p.wide = w)
    {args : Words w} (dims : args.map List.length = sizes p)
    (norm : BitVec (8*w) → BitVec (8*w)) (cpu : Stage (BitVec (8*w)))
    (old : Nat → BitVec (8*w)) :
    cpuRequest p norm cpu old (block w args.flatten) =
      some ((block w (outputs p norm cpu old args)).map Fin.val) := by
  rw [cpuRequest, TensorNative.response, (input_frame p format args dims).2.1, host_bytes]
  rfl

/-! Read the result as a slice of the linear byte memory starting at
the index returned by the checked Wasm call. The entire unused prefix
is discarded, including stale scratch that never influences an operand. -/
def memoryBytes (w count : Nat) (m : Nat → BitVec (8*w)) :=
  block w ((List.range count).map m)

theorem output_slice {w : Nat} (p : Plan) (m : Nat → BitVec (8*w)) :
    ((memoryBytes w p.capacity m).drop (w * p.output.base)).take
        (w * p.output.dims.area) =
      block w (extract p.output m) := by
  have append (x y : List (BitVec (8*w))) :
      block w (x ++ y) = block w x ++ block w y := by simp [block]
  have before := block_length w ((List.range p.output.base).map m)
  rw [List.length_map, List.length_range, Nat.mul_comm p.output.base w] at before
  have count := block_length w (extract p.output m)
  simp only [extract, List.length_map, List.length_range] at count
  rw [Nat.mul_comm p.output.dims.area w] at count
  rw [memoryBytes, Plan.capacity, Block.stop, List.range_add,
    List.map_append, append, ← before, List.drop_left, List.map_map]
  simp only [Function.comp_def, ← count, List.take_length, extract]

def webRequest {w : Nat} (p : Plan) (norm : BitVec (8*w) → BitVec (8*w))
    (web : Stage (BitVec (8*w))) (old : Nat → BitVec (8*w)) (data : List Byte) :
    Option (List Byte) := do
  -- The caller copies the actual data and supplies its true length.
  let args ← TensorNative.read w (sizes p) (data.map Fin.val)
  let call := invoke (kernel 0 (publish p norm web)) p data.length (install args old)
  let offset ← call.1
  return ((memoryBytes w p.capacity call.2).drop offset).take (w * p.output.dims.area)

theorem web_success {w : Nat} {p : Plan} (format : width p.wide = w)
    {args : Words w} (dims : args.map List.length = sizes p)
    (norm : BitVec (8*w) → BitVec (8*w)) (web : Stage (BitVec (8*w)))
    (old : Nat → BitVec (8*w)) :
    webRequest p norm web old (block w args.flatten) =
      some (block w (outputs p norm web old args)) := by
  obtain ⟨_, read, size⟩ := input_frame p format args dims
  simp only [webRequest, read, size, invoke, ite_true, format]
  exact congrArg some (output_slice p (executePlan p 0 norm web args old))

/-- This proposition includes all bytes and the exact output length.
The engines can start with arbitrarily different workspace contents. -/
def Agreement {w : Nat} (p : Plan) (norm : BitVec (8*w) → BitVec (8*w))
    (cpu gpu web : Stage (BitVec (8*w))) : Prop :=
  ∀ args : Words w, args.map List.length = sizes p →
    ∀ hostMem deviceMem webMem,
      let input := block w args.flatten
      ∃ answer : List Byte,
        cpuRequest p norm cpu hostMem input = some (answer.map Fin.val) ∧
        deviceRequest p norm gpu deviceMem input = some answer ∧
        webRequest p norm web webMem input = some answer ∧
        answer.length = w * p.output.dims.area

theorem agreement {w : Nat} {p : Plan} (cert : Certified p) (format : width p.wide = w)
    {norm : BitVec (8*w) → BitVec (8*w)} (canon : ∀ x, norm (norm x) = norm x)
    {cpu gpu web : Stage (BitVec (8*w))}
    (a : Respects norm gpu cpu) (b : Respects norm web cpu) :
    Agreement p norm cpu gpu web := by
  intro args dims hostMem deviceMem webMem
  refine ⟨block w (outputs p norm cpu hostMem args), host_success format dims _ _ _,
    ?_, ?_, ?_⟩
  · rw [device_success format dims, outputs, equal_blocks cert 0 canon a dims deviceMem hostMem]
    rfl
  · rw [web_success format dims, outputs, equal_blocks cert 0 canon b dims webMem hostMem]
    rfl
  · simp [outputs, extract, block_length, Nat.mul_comm]

theorem portable32 {spec cpu gpu web : TensorBytes.Engine}
    (hc : TensorBytes.Strict spec cpu) (hg : TensorBytes.Strict spec gpu)
    (hw : TensorBytes.Strict spec web) {p : Plan}
    (cert : Certified p) (kind : p.wide = false) :
    Agreement (w := 4) p TensorBytes.normalize (stage32 .cpu cpu)
      (stage32 .cuda gpu) (stage32 .wasm web) :=
  agreement cert (by simp [width, kind]) TensorBytes.normalize_idempotent
    (respects32 hg hc _ _) (respects32 hw hc _ _)

theorem portable64 {spec cpu gpu web : Tensor64.Engine}
    (hc : Tensor64.Strict spec cpu) (hg : Tensor64.Strict spec gpu)
    (hw : Tensor64.Strict spec web) {p : Plan}
    (cert : Certified p) (kind : p.wide = true) :
    Agreement (w := 8) p Tensor64.publish (stage64 .cpu cpu)
      (stage64 .cuda gpu) (stage64 .wasm web) :=
  agreement cert (by simp [width, kind])
    (by simp [Tensor64.publish_eq, Binary64.idempotent])
    (respects64 hg hc _ _) (respects64 hw hc _ _)

/-- Encoder acceptance certifies a plan and its unique file. Agreement
below is about that plan's semantics under its strict arithmetic laws.
The virtual machine and both native compilers remain outside this theorem. -/
theorem accepted {sources : List String} {entry : String} {data : List Nat}
    (pass : TensorWasm.accept sources entry data) :
    ∃ p, TensorSource.read sources entry = .ok p ∧ data = TensorWasm.image entry p ∧
      Certified p ∧ packed 0 p.inputs ∧
      (p.wide = false → ∀ {spec cpu gpu web : TensorBytes.Engine},
        TensorBytes.Strict spec cpu → TensorBytes.Strict spec gpu → TensorBytes.Strict spec web →
        Agreement (w := 4) p TensorBytes.normalize (stage32 .cpu cpu)
          (stage32 .cuda gpu) (stage32 .wasm web)) ∧
      (p.wide = true → ∀ {spec cpu gpu web : Tensor64.Engine},
        Tensor64.Strict spec cpu → Tensor64.Strict spec gpu → Tensor64.Strict spec web →
        Agreement (w := 8) p Tensor64.publish (stage64 .cpu cpu)
          (stage64 .cuda gpu) (stage64 .wasm web)) := by
  obtain ⟨p,src,cert,file⟩ := TensorWasm.accepted pass
  have tight : packed 0 p.inputs := by
    simp only [TensorWasm.accept, src, Bool.and_eq_true, check] at pass
    exact pass.1.1.2
  exact ⟨p,src,file,cert,tight,fun mode _ _ _ _ a b c => portable32 a b c cert mode,
    fun mode _ _ _ _ a b c => portable64 a b c cert mode⟩

/-- An arbitrary finite byte string is the exact little-endian expansion
of its unsigned value at that width. This includes all NaN payloads. -/
theorem byte_inverse (bs : List Byte) :
    little bs.length (readLittle bs) = bs ∧ readLittle bs < 256 ^ bs.length := by
  induction bs with
  | nil => exact ⟨rfl, by decide⟩
  | cons b bs ih =>
    have small := b.isLt
    have lo : (b.val + 256 * readLittle bs) % 256 = b.val := by omega
    have hi : (b.val + 256 * readLittle bs) / 256 = readLittle bs := by omega
    have byte : (⟨(b.val + 256 * readLittle bs) % 256, Nat.mod_lt _ (by decide)⟩ : Byte) = b :=
      Fin.ext lo
    simp only [List.length_cons, readLittle, little, Nat.pow_succ]
    rw [byte, hi, ih.1]
    exact ⟨rfl, by omega⟩

theorem decode_word (w : Nat) (bs : List Byte) (count : bs.length = w) :
    little w (BitVec.ofNat (8*w) (readLittle bs)).toNat = bs := by
  subst w
  obtain ⟨inv, bound⟩ := byte_inverse bs
  have fit : readLittle bs < 2^(8*bs.length) := by simpa [Nat.pow_mul] using bound
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  exact inv

theorem unpack_words {w n : Nat} {bytes : List Byte} (len : bytes.length = n*w) :
    ∃ xs : List (BitVec (8*w)), xs.length = n ∧ block w xs = bytes := by
  induction n generalizing bytes with
  | zero =>
    have : bytes = [] := by apply List.eq_nil_of_length_eq_zero; simpa using len
    exact ⟨[], rfl, this.symm⟩
  | succ n ih =>
    rw [Nat.succ_mul] at len
    have first : (bytes.take w).length = w := List.length_take_of_le (by omega)
    obtain ⟨tail, nlast, rest⟩ := ih (bytes := bytes.drop w) (by rw [List.length_drop]; omega)
    refine ⟨BitVec.ofNat _ (readLittle (bytes.take w)) :: tail, by simp [nlast], ?_⟩
    change little w (BitVec.ofNat (8*w) (readLittle (bytes.take w))).toNat ++ block w tail = _
    rw [decode_word _ _ first, rest, List.take_append_drop]

theorem unpack_frame {w : Nat} {p : Plan} (format : width p.wide = w)
    {data : List Byte} (len : data.length = width p.wide * cells p.inputs) :
    ∃ args : Words w, args.map List.length = sizes p ∧ block w args.flatten = data := by
  rw [format, Nat.mul_comm w] at len
  obtain ⟨words, count, bytes⟩ := unpack_words len
  obtain ⟨args, ok⟩ := TensorNative.split_complete (sizes := sizes p) (xs := words) count.symm
  obtain ⟨a,b,_⟩ := TensorNative.exact_split ok
  exact ⟨args, a, by rw [b, bytes]⟩

theorem raw_agreement {w : Nat} {p : Plan} {norm : BitVec (8*w) → BitVec (8*w)}
    {cpu gpu web : Stage (BitVec (8*w))} (agree : Agreement p norm cpu gpu web)
    (format : width p.wide = w) {data : List Byte}
    (length : data.length = width p.wide * cells p.inputs)
    (hostMem deviceMem webMem : Nat → BitVec (8*w)) :
    ∃ answer : List Byte,
      cpuRequest p norm cpu hostMem data = some (answer.map Fin.val) ∧
      deviceRequest p norm gpu deviceMem data = some answer ∧
      webRequest p norm web webMem data = some answer ∧
      answer.length = w * p.output.dims.area := by
  obtain ⟨args, dims, rfl⟩ := unpack_frame format length
  exact agree args dims hostMem deviceMem webMem

theorem raw_failure {w : Nat} {p : Plan} (format : width p.wide = w)
    (norm : BitVec (8*w) → BitVec (8*w)) (cpu gpu web : Stage (BitVec (8*w)))
    {data : List Byte} (bad : data.length ≠ width p.wide * cells p.inputs)
    (hostMem deviceMem webMem : Nat → BitVec (8*w)) :
    cpuRequest p norm cpu hostMem data = none ∧
    deviceRequest p norm gpu deviceMem data = none ∧
    webRequest p norm web webMem data = none := by
  obtain ⟨hf, hr, _⟩ := wrong_frame p data (kernel 0 web) webMem bad
  rw [format] at hf hr
  simp [cpuRequest, TensorNative.response, hr, deviceRequest, request, hf, webRequest]

theorem installed_prefix {p : Plan} {args : List (List α)}
    (dims : args.map List.length = sizes p) (old : Nat → α) :
    (List.range (cells p.inputs)).map (install args old) = args.flatten := by
  have n : args.flatten.length = cells p.inputs := by
    rw [List.length_flatten, dims]; rfl
  refine List.ext_getElem (by simp [n]) ?_
  intro i _ live
  rw [List.getElem_map, List.getElem_range, install, dite_eq_left live]

theorem packed_extract {pos : Nat} {bs : List Block} (ok : packed pos bs)
    (m : Nat → α) {args : List (List α)}
    (dims : args.map List.length = bs.map (fun b => b.dims.area))
    (same : (List.range (cells bs)).map (fun i => m (pos+i)) = args.flatten) :
    bs.map (fun b => extract b m) = args := by
  induction bs generalizing pos args with
  | nil => simpa using dims.symm
  | cons b bs ih =>
    simp only [packed, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases args with
    | nil => simp at dims
    | cons x xs =>
      simp only [List.map_cons, List.cons.injEq] at dims
      rw [show cells (b::bs) = b.dims.area + cells bs from rfl, List.range_add,
        List.map_append, List.map_map, List.flatten_cons] at same
      obtain ⟨head, rest⟩ := List.append_inj same (by simp [dims.1])
      rw [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih ok.2 dims.2 ?_⟩
      · simpa only [extract, ok.1.1] using head
      · simpa only [Block.stop, ok.1.1, Function.comp_def, Nat.add_assoc] using rest

/-- Reading the input blocks at their declared absolute offsets recovers
all matrices in the original order, before any workspace writes. -/
theorem installed_matrices {p : Plan} (ok : packed 0 p.inputs)
    {args : List (List α)} (dims : args.map List.length = sizes p) (old : Nat → α) :
    p.inputs.map (fun b => extract b (install args old)) = args := by
  apply packed_extract ok _ dims
  simpa only [Nat.zero_add] using installed_prefix dims old

#print axioms octets
#print axioms host_bytes
#print axioms packed_bytes
#print axioms input_frame
#print axioms wrong_frame
#print axioms canonical32
#print axioms canonical64
#print axioms stripe_exact
#print axioms schedule32
#print axioms schedule64
#print axioms stage_bytes32
#print axioms stage_bytes64
#print axioms inputs32
#print axioms respects32
#print axioms respects64
#print axioms operand_reads
#print axioms composed
#print axioms publishes
#print axioms installed
#print axioms visible
#print axioms equal_blocks
#print axioms device_success
#print axioms host_success
#print axioms output_slice
#print axioms web_success
#print axioms agreement
#print axioms portable32
#print axioms portable64
#print axioms accepted
#print axioms byte_inverse
#print axioms decode_word
#print axioms unpack_words
#print axioms unpack_frame
#print axioms raw_agreement
#print axioms raw_failure
#print axioms installed_prefix
#print axioms packed_extract
#print axioms installed_matrices

end Sator.TensorPortable
