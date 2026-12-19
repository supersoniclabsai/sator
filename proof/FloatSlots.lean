import FloatBindingLaw

/-! Recover straight-line arithmetic from the decoded Wasm, independently
    of the source. Empty slots cannot be read. Assignments may only
    initialize fresh slots at indices 6 and above. -/
namespace Sator.FloatSource.Slots
open Machine.Formula Machine.Chain Binary64

inductive Cell where
  | word
  | empty
  | ready (tree : Expr)
  deriving DecidableEq

structure State where
  cells : Array Cell
  stack : List Expr

inductive Cmd where
  | load (i : Nat)
  | store (i : Nat)
  | lit (v : Bits)
  | unary (op : Unary)
  | binary (op : Binary)

def start (n : Nat) : State :=
  ⟨([Cell.ready (.leaf .first),.ready (.leaf .second),.empty,.empty,.word,.word] ++
    List.replicate n Cell.empty).toArray,[]⟩

def step (s : State) : Cmd → Option State
  | .load i =>
    match s.cells[i]? with
    | some (.ready v) => some ⟨s.cells,v::s.stack⟩
    | _ => none
  | .store i =>
    match s.stack with
    | [v] => if i ≥ 6 ∧ s.cells[i]? = some .empty then
        some ⟨s.cells.setIfInBounds i (.ready v),[]⟩ else none
    | _ => none
  | .lit v => some ⟨s.cells,.leaf (.literal v)::s.stack⟩
  | .unary op =>
    match s.stack with
    | e::tail => some ⟨s.cells,.unary op e::tail⟩
    | [] => none
  | .binary op =>
    match s.stack with
    | r::l::tail => some ⟨s.cells,.binary op l r::tail⟩
    | _ => none

/-- Enforce the expansion bound before a result is available for reuse.
    This also bounds the cost of comparisons on adversarial DAGs. -/
def small (s : State) : Bool :=
  match s.stack with
  | [] => true
  | v::_ => decide (count v ≤ 120)

def run : List Cmd → State → Option Expr
  | [],s =>
    match s.stack with
    | [z] => if s.cells[2]? = some .empty then some z else none
    | _ => none
  | c::cs,s => do
    let t ← step s c
    guard (small t)
    run cs t

def Cmd.wasm : Cmd → Machine.Ins
  | .load i => .read i
  | .store i => .write i
  | .lit v => .literal (.double v)
  | .unary op => .op op.wasm
  | .binary op => .op op.wasm

def decode : Machine.Ins → Option Cmd
  | .read i => some (.load i)
  | .write i => some (.store i)
  | .literal (.double v) => some (.lit v)
  | .op 0x9a => some (.unary .neg)
  | .op 0x99 => some (.unary .abs)
  | .op 0x9f => some (.unary .sqrt)
  | .op 0xa0 => some (.binary .add)
  | .op 0xa1 => some (.binary .sub)
  | .op 0xa2 => some (.binary .mul)
  | .op 0xa3 => some (.binary .div)
  | _ => none

def code (ops : List Cmd) := ops.map Cmd.wasm ++ Machine.Extrema.publish

def method (n : Nat) (ops : List Cmd) : Machine.Func :=
  ⟨[0x7c,0x7c],0x7c,Machine.Extrema.slots ++ List.replicate n (.double 0),code ops⟩

/-- Keep an exact byte check as well as the symbolic interpreter. -/
def check (name : String) (web : WasmBytes.Data) (accept : Nat → List Cmd → Bool)
    (e : Expr) : Bool :=
  match Machine.decodeModule name web with
  | none => false
  | some m =>
    match m.functions[m.entry]? with
    | none => false
    | some f =>
      let n := f.locals.length - 4
      let body := f.instructions.take (f.instructions.length - 7)
      if n ≤ 95 ∧ body.length ≤ 512 then
        match body.mapM decode with
        | none => false
        | some ops =>
          f.args == [0x7c,0x7c] && f.ret == 0x7c && decide (f.locals = (method n ops).locals) &&
          Machine.Primitive.sameCode f.instructions (code ops) && decide (ops.length ≤ 512) &&
          decide (run ops (start n) = some e) && accept n ops
      else false

theorem layout {entry : String} {web : WasmBytes.Data} {accept : Nat → List Cmd → Bool} {e : Expr}
    (ok : check entry web accept e) :
    ∃ m n ops, Machine.decodeModule entry web = some m ∧
      m.functions[m.entry]? = some (method n ops) ∧ n ≤ 95 ∧ ops.length ≤ 512 ∧
      run ops (start n) = some e ∧ accept n ops := by
  unfold check at ok
  split at ok
  · contradiction
  rename_i m decoded
  split at ok
  · contradiction
  rename_i f chosen
  dsimp only at ok
  split at ok
  · rename_i bound
    split at ok
    · contradiction
    rename_i ops _
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨args,ret⟩,ls⟩,body⟩,length⟩,ran⟩,accepted⟩ := ok
    refine ⟨m,_,ops,decoded,?_,bound.1,length,ran,accepted⟩
    rw [chosen]
    apply congrArg some
    have equal := Machine.Primitive.sameCode_sound body
    cases f
    simp only [method] at ls args ret equal ⊢
    congr 1
  contradiction

#print axioms layout
end Sator.FloatSource.Slots
