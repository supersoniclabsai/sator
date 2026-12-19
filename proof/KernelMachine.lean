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

/-- Flat call stack and one global step budget. No host function imports. -/
def runTraced (book : Array Func) (entry : Nat) (args : List W) (initial : Store)
    (fuel : Nat) : Option ((List W × Store) × Transfers) := do
  let mut events : Transfers := some []
  let mut fn ← book[entry]?
  let mut locals ← enter fn args
  let mut stack : List W := []
  let mut calls : List Caller := []
  let mut pc := 0
  let mut h := initial
  for _ in [:fuel] do
    let here := pc
    let op ← if here == fn.code.size && fn.result == .unit then some Inst.ret
      else fn.code[here]?
    pc := pc+1
    match op with
    | .const n => stack := word n :: stack
    | .get i => stack := (← locals[i]?) :: stack
    | .set i =>
      let x::s := stack | none
      guard (i < locals.size)
      locals := locals.setIfInBounds i x
      stack := s
    | .call id =>
      let callee ← book[id]?
      guard (calls.length < 512)
      let (actual,rest) := stack.splitAt callee.params.length
      if calls.isEmpty && vectorABI callee then
        events := capture events id false actual h
      calls := ⟨id,fn,pc,locals,rest⟩ :: calls
      locals ← enter callee actual.reverse
      stack := []
      fn := callee
      pc := 0
    | .ret =>
      guard (stack.length == if fn.result == .unit then 0 else 1)
      match calls with
      | [] => return ((stack,h),events.map List.reverse)
      | c::cs =>
        if cs.isEmpty && vectorABI fn then
          events := capture events c.callee true stack h
        fn := c.fn
        pc := c.pc
        locals := c.locals
        stack := stack ++ c.operands
        calls := cs
    | .drop =>
      let _::s := stack | none
      stack := s
    | .cond _ | .exitIf =>
      let c::s := stack | none
      stack := s
      let branch := match op with
        | .exitIf => c != 0
        | _ => c == 0
      if branch then pc ← fn.jump[here]?
    | .otherwise | .repeatLoop => pc ← fn.jump[here]?
    | .finish | .loopStart => pure ()
    | .load =>
      let p::s := stack | none
      stack := (← readWord h p) :: s
    | .store =>
      let v::p::s := stack | none
      h ← storeWord h p v
      stack := s
    | .address =>
      let i::p::s := stack | none
      stack := (← addressOf h p i) :: s
    | .alloc =>
      let v::n::s := stack | none
      stack := cursor h :: s
      h ← allocateWords h n v
    | .eqz =>
      let x::s := stack | none
      stack := Core.bit (x == 0) :: s
    | .alu _ | .div | .rem | .shl | .shr =>
      let y::x::s := stack | none
      stack := (← arithmetic op x y) :: s
  none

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
