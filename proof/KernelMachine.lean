import KernelWasm

/-! Executable semantics of the independently reconstructed mutable kernel
    instructions. The heap contains allocated words only. Addresses on the
    operand stack are Wasm byte offsets. A missing value denotes rejection,
    including unsupported ABIs, traps and exhausted budgets. -/
namespace Sator.KernelSource.Web.Machine
abbrev W := Core.W
abbrev Store := Array W

def word (n : Nat) : W := BitVec.ofNat 32 n

def cursor (h : Store) : W := word (4*h.size)

def allocateWords (h : Store) (n v : W) : Option Store :=
  if 4*(h.size+1+n.toNat) ≤ heapEnd then
    some (h.push n ++ Array.replicate n.toNat v)
  else none

def readWord (h : Store) (p : W) : Option W :=
  if p.toNat % 4 == 0 then h[p.toNat / 4]? else none

def storeWord (h : Store) (p v : W) : Option Store :=
  if p.toNat % 4 == 0 && p.toNat / 4 < h.size then
    some (h.setIfInBounds (p.toNat / 4) v)
  else none

def addressOf (h : Store) (p i : W) : Option W := do
  let n ← readWord h p
  if i.toNat ≥ n.toNat then none else some (p + (i+1)*4)

structure Func where
  params : List Ty
  result : Ty
  locals : Nat
  code : Array Inst
  jump : Array Nat

inductive Label where
  | test (pc : Nat) (value : Bool)
  | alt (pc : Nat)
  | loop (pc : Nat)
  | exit (start test : Nat)

/-- Match all branch boundaries before execution, including untaken arms. -/
def prepare (m : Method) : Option Func := do
  let code := m.code.toArray
  let mut jump := Array.replicate code.size 0
  let mut stack : List Label := []
  for pc in [:code.size] do
    let op ← code[pc]?
    match op with
    | .cond v => stack := .test pc v :: stack
    | .otherwise =>
      let .test i _ :: rest := stack | none
      jump := jump.setIfInBounds i (pc+1)
      stack := .alt pc :: rest
    | .finish =>
      match stack with
      | .test i false :: rest | .alt i :: rest =>
        jump := jump.setIfInBounds i (pc+1)
        stack := rest
      | _ => none
    | .loopStart => stack := .loop pc :: stack
    | .exitIf =>
      let .loop start :: rest := stack | none
      stack := .exit start pc :: rest
    | .repeatLoop =>
      let .exit start test :: rest := stack | none
      jump := (jump.setIfInBounds test (pc+1)).setIfInBounds pc (start+1)
      stack := rest
    | _ => pure ()
  guard stack.isEmpty
  return ⟨m.params,m.result,m.locals,code,jump⟩

def arithmetic (op : Inst) (x y : W) : Option W :=
  match op with
  | .alu a => some (a.eval x y)
  | .div => if y = 0 then none else some (x / y)
  | .rem => if y = 0 then none else some (x % y)
  | .shl => some (x <<< (y.toNat % 32))
  | .shr => some (x >>> (y.toNat % 32))
  | _ => none

structure Caller where
  callee : Nat
  fn : Func
  pc : Nat
  locals : Array W
  operands : List W

def enter (f : Func) (args : List W) : Option (Array W) := do
  guard (args.length == f.params.length)
  for (t,v) in f.params.zip args do
    if t == .bit then guard (v.toNat ≤ 1)
  return args.toArray ++ Array.replicate f.locals 0

def vectorWords (h : Store) (ptr : W) : Option (List Nat) := do
  let n ← readWord h ptr
  let first := ptr.toNat / 4 + 1
  guard (0 < n.toNat && n.toNat < 1048576 && first + n.toNat ≤ h.size)
  return (h.extract first (first+n.toNat)).toList.map BitVec.toNat

def outputWords (h : Store) (ptr : W) : Option (List Nat) := do
  guard (ptr.toNat ≥ heapStart)
  vectorWords h ptr

/-- Direct vector calls from the entry point, in reverse order while
    executing. Each event records the method index, whether this is a
    return, and all the U32 words at the instant of transfer. At most two
    calls are retained. An overflow or invalid snapshot invalidates only
    the observation, never the underlying execution. -/
abbrev Transfer := Nat × Bool × List Nat
abbrev Transfers := Option (List Transfer)

def capture (events : Transfers) (id : Nat) (returning : Bool)
    (values : List W) (h : Store) : Transfers := do
  let seen ← events
  guard (seen.length < 4)
  let [ptr] := values | none
  let words ← if returning then outputWords h ptr else vectorWords h ptr
  return (id,returning,words) :: seen

def vectorABI (f : Func) := f.params == [.shared] && f.result == .owned

/-- Non-memory state of one decoded kernel. An effect is the pending
    memory operation of this instruction, never another unit of fuel. -/
structure Registers where
  fn : Func
  pc : Nat
  locals : Array W
  stack : List W
  calls : List Caller

inductive Effect where
  | plain
  | load (p : W)
  | store (p v : W)
  | address (p i : W)
  | alloc (n v : W)
  | observe (id : Nat) (returning : Bool) (values : List W)

inductive Transition where
  | done (stack : List W)
  | more (effect : Effect) (next : Registers)

def dispatch (book : Array Func) (r : Registers) : Option Transition := do
  let ⟨fn,here,locals,stack,calls⟩ := r
  let op ← if here == fn.code.size && fn.result == .unit then some Inst.ret else fn.code[here]?
  let pc := here+1
  match op with
  | .const n => return .more .plain ⟨fn,pc,locals,word n::stack,calls⟩
  | .get i => return .more .plain ⟨fn,pc,locals,(← locals[i]?)::stack,calls⟩
  | .set i =>
    let x::s := stack | none
    guard (i < locals.size)
    return .more .plain ⟨fn,pc,locals.setIfInBounds i x,s,calls⟩
  | .call id =>
    let callee ← book[id]?
    guard (calls.length < 512)
    let (actual,rest) := stack.splitAt callee.params.length
    let obs := if calls.isEmpty && vectorABI callee then Effect.observe id false actual else .plain
    let frame := Caller.mk id fn pc locals rest
    return .more obs ⟨callee,0,← enter callee actual.reverse,[],frame::calls⟩
  | .ret =>
    guard (stack.length == if fn.result == .unit then 0 else 1)
    match calls with
    | [] => return .done stack
    | c::cs =>
      let obs := if cs.isEmpty && vectorABI fn then Effect.observe c.callee true stack else .plain
      return .more obs ⟨c.fn,c.pc,c.locals,stack ++ c.operands,cs⟩
  | .drop =>
    let _::s := stack | none
    return .more .plain ⟨fn,pc,locals,s,calls⟩
  | .cond _ | .exitIf =>
    let c::s := stack | none
    let branch := match op with
      | .exitIf => c != 0
      | _ => c == 0
    let dest ← if branch then fn.jump[here]? else some pc
    return .more .plain ⟨fn,dest,locals,s,calls⟩
  | .otherwise | .repeatLoop => return .more .plain ⟨fn,← fn.jump[here]?,locals,stack,calls⟩
  | .finish | .loopStart => return .more .plain ⟨fn,pc,locals,stack,calls⟩
  | .load =>
    let p::s := stack | none
    return .more (.load p) ⟨fn,pc,locals,s,calls⟩
  | .store =>
    let v::p::s := stack | none
    return .more (.store p v) ⟨fn,pc,locals,s,calls⟩
  | .address =>
    let i::p::s := stack | none
    return .more (.address p i) ⟨fn,pc,locals,s,calls⟩
  | .alloc =>
    let v::n::s := stack | none
    return .more (.alloc n v) ⟨fn,pc,locals,s,calls⟩
  | .eqz =>
    let x::s := stack | none
    return .more .plain ⟨fn,pc,locals,Core.bit (x == 0)::s,calls⟩
  | .alu _ | .div | .rem | .shl | .shr =>
    let y::x::s := stack | none
    return .more .plain ⟨fn,pc,locals,(← arithmetic op x y)::s,calls⟩

abbrev StepResult (σ : Type) := Registers × σ × Transfers
abbrev Exit (σ : Type) := (List W × σ) × Transfers
abbrev Handler (σ : Type) := Effect → Registers → σ → Transfers → Option (StepResult σ)

def Registers.push (r : Registers) (x : W) := { r with stack := x :: r.stack }

def dense : Handler Store
  | .plain,r,h,t => some (r,h,t)
  | .load p,r,h,t => do return (r.push (← readWord h p),h,t)
  | .store p v,r,h,t => do return (r,← storeWord h p v,t)
  | .address p i,r,h,t => do return (r.push (← addressOf h p i),h,t)
  | .alloc n v,r,h,t => do
    let p := cursor h
    return (r.push p,← allocateWords h n v,t)
  | .observe id back vs,r,h,t => some (r,h,capture t id back vs h)

/-- A single decreasing budget covers calls, returns and loop iterations.
    Recording an observation consumes no extra instruction. -/
def drive {σ : Type} (handle : Handler σ) (book : Array Func) :
    Nat → Registers → σ → Transfers → Option (Exit σ)
  | 0,_,_,_ => none
  | fuel+1,r,h,t =>
    match dispatch book r with
    | none => none
    | some (.done stack) => some ((stack,h),t.map List.reverse)
    | some (.more op next) =>
      match handle op next h t with
      | none => none
      | some (r',h',t') => drive handle book fuel r' h' t'

def runWith {σ : Type} (handle : Handler σ) (book : Array Func) (entry : Nat) (args : List W)
    (initial : σ) (fuel : Nat) : Option (Exit σ) := do
  let fn ← book[entry]?
  let locals ← enter fn args
  drive handle book fuel ⟨fn,0,locals,[],[]⟩ initial (some [])

def runTraced := runWith dense

def run (book : Array Func) (entry : Nat) (args : List W) (initial : Store)
    (fuel : Nat) : Option (List W × Store) :=
  (runTraced book entry args initial fuel).map Prod.fst

/-- Fresh instance, vector at address zero and zeroed input padding.
    The reader may pass a vector of U32 words to a second stage. -/
def start (input : List Nat) : Option Store :=
  if input.length < heapStart / 4 ∧ input.all (· < 2^32) then
    some (((input.length :: input).map word).toArray ++
      Array.replicate (heapStart / 4 - input.length - 1) 0)
  else none

def invokeWithTransfers (methods : List Method) (id : Nat) (input : List Nat)
    (fuel : Nat) : Option (List Nat × Transfers) := do
  let book := (← methods.mapM prepare).toArray
  let entry ← book[id]?
  guard (vectorABI entry)
  let (([ptr],h),events) ← runTraced book id [0] (← start input) fuel | none
  return (← outputWords h ptr,events)

def invokeWords (methods : List Method) (id : Nat) (input : List Nat)
    (fuel : Nat) : Option (List Nat) :=
  (invokeWithTransfers methods id input fuel).map Prod.fst

/-- Executable modules must contain bytes, never truncated MIR words. -/
def invoke (methods : List Method) (id : Nat) (input : List Nat)
    (fuel : Nat) : Option (List Nat) := do
  let data ← invokeWords methods id input fuel
  guard (data.all (· < 256))
  return data

def request (src entry : String) : List Nat :=
  entry.utf8ByteSize :: ((entry ++ src).toUTF8.data.toList.map UInt8.toNat)

end Sator.KernelSource.Web.Machine
