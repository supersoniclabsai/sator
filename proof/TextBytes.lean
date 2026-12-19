import CAbiBytes

/-! Deterministic text for a checked scalar program and two target models.
    Text validation is separate from validation of third-party toolchains. -/
namespace Sator.TextBytes
open Core

/-- Static token, unsigned decimal integer, or code points from a symbol.
    Each part retains its exact spelling, including every whitespace byte. -/
inductive Part where
  | lit (s : String)
  | num (n : Nat)
  | label (codes : List Nat)
  deriving DecidableEq, Repr

abbrev Parts := List Part

/-- A request for too few splits leaves the entire remainder intact.
    A request for extra splits only introduces empty blocks. -/
def blocks : Nat → Parts → List Parts
  | 0, xs => [xs]
  | k+1, xs => xs.take 256 :: blocks k (xs.drop 256)

theorem blocks_ok (k : Nat) (xs : Parts) : (blocks k xs).flatten = xs := by
  induction k generalizing xs with
  | zero => simp [blocks]
  | succ k ih => rw [blocks,List.flatten_cons,ih,List.take_append_drop]

theorem joined {xs : Parts} {chunks : List Parts}
    (ok : blocks (chunks.length - 1) xs = chunks) : xs = chunks.flatten := by
  exact (blocks_ok (chunks.length - 1) xs).symm.trans (congrArg List.flatten ok)

#print axioms blocks_ok
#print axioms joined

-- Resolve constructor names directly in long static emissions. Expected-type
-- inference across deeply nested list concatenations can dominate checking.
open Part

def Part.text : Part → String
  | .lit s => s
  | .num n => toString n
  | .label ns => CAbi.name ns

def render (xs : Parts) : String := String.join (xs.map Part.text)

theorem render_append (a b : Parts) : render (a ++ b) = render a ++ render b := by
  simp [render]

theorem render_num (n : Nat) : render [num n] = toString n := by simp [render, Part.text]

def symbol (label : List Nat) : Parts := [lit "st_", Part.label label]

theorem render_symbol (label : List Nat) :
    render (symbol label) = Interop.exported (CAbi.name label) := by
  simp [render, symbol, Part.text, Interop.exported]

def opSigns : Op → Parts
  | .add => [lit "+"] | .sub => [lit "-"] | .mul => [lit "*"]
  | .band => [lit "&"] | .bor => [lit "|"] | .bxor => [lit "^"]
  | .eq => [lit "=", lit "="]
  | .ne => [lit "!", lit "="]
  | .lt => [lit "<"]
  | .le => [lit "<", lit "="]
  | .gt => [lit ">"]
  | .ge => [lit ">", lit "="]

theorem render_op (op : Op) : render (opSigns op) = CAbi.infixOp op := by cases op <;> rfl

def width : Ty → Parts
  | .word => [lit "[", num 31, lit ":", num 0, lit "]", lit " "]
  | .bit => []

def wire (i : Nat) : Parts := [lit "v"] ++ [num i]

def ports : List Ty → Nat → Parts
  | [], _ => []
  | t :: ts, n => [lit " ", lit " ", lit "input", lit " ", lit "wire", lit " "] ++ width t ++ wire n ++
    [lit ",", lit "\n"] ++ ports ts (n+1)

/-! Each declaration carries the type of its sole driver. -/

structure Wire where
  ty : Ty
  driver : Target.Gate

def circuit : List Inst → Nat → Ctx → Option (List Wire)
  | [], _, _ => some []
  | i :: rest, n, Γ => do
    let t ← infer CAbi.noImports Γ i
    let wires ← circuit rest (n+1) (put Γ n (some t))
    return ⟨t, Target.gate i⟩ :: wires

def wireText (t : Ty) : Target.Gate → Parts
  | .const x =>
    (match t with
     | .word => [num 32, lit "'", lit "d"]
     | .bit => [num 1, lit "'", lit "b"]) ++ [num x.toNat]
  | .bin op a b => wire a ++ [lit " "] ++ opSigns op ++ [lit " "] ++ wire b
  | .mux c y n => wire c ++ [lit " ", lit "?", lit " "] ++ wire y ++ [lit " ", lit ":", lit " "] ++ wire n

def declarations : List Wire → Nat → Parts
  | [], _ => []
  | w :: rest, n =>
    [lit " ", lit " ", lit "wire", lit " "] ++ width w.ty ++ wire n ++ [lit ";", lit "\n",
      lit " ", lit " ", lit "assign", lit " "] ++ wire n ++ [lit " ", lit "=", lit " "] ++
    wireText w.ty w.driver ++ [lit ";", lit "\n"] ++ declarations rest (n+1)

def rtlFile (label : List Nat) (types : List Ty) (gates : List Wire) (r : Nat) (out : Ty) : Parts :=
  [lit "module", lit " "] ++ symbol label ++ [lit "(", lit "\n"] ++ ports types 0 ++
  [lit " ", lit " ", lit "output", lit " ", lit "wire", lit " "] ++ width out ++ [lit "out", lit "\n",
    lit ")", lit ";", lit "\n"] ++ declarations gates types.length ++
  [lit " ", lit " ", lit "assign", lit " ", lit "out", lit " ", lit "=", lit " "] ++ wire r ++
    [lit ";", lit "\n",
    lit "endmodule", lit "\n"]

/-- An empty list represents a failed translation. Validation additionally
    requires checking the whole block and the selected output. -/
def verilogParts (label : List Nat) (types : List Ty) (code : List Inst) (r : Nat) (out : Ty) : Parts :=
  match circuit code types.length (CAbi.context types) with
  | some gates => rtlFile label types gates r out
  | none => []

def verilog (label : List Nat) (types : List Ty) (code : List Inst) (r : Nat) (out : Ty) : String :=
  render (verilogParts label types code r out)

def verilogBytes (label : List Nat) (types : List Ty) (code : List Inst) (r : Nat) (out : Ty) :=
  CAbi.utf8 (verilog label types code r out)

def truncate : Ty → W → W
  | .word, x => x
  | .bit, x => x &&& 1

theorem truncation {t : Ty} {x : W} (ok : Well t x) : truncate t x = x := by
  cases t with
  | word => rfl
  | bit => rcases ok with rfl | rfl <;> decide

def drive (ρ : Env) : Target.Gate → W
  | .const x => x
  | .bin op a b => op.eval (ρ a) (ρ b)
  | .mux c y n => if ρ c = 1 then ρ y else ρ n

def simulate : List Wire → Nat → Env → Env
  | [], _, ρ => ρ
  | w :: rest, n, ρ =>
    simulate rest (n+1) (put ρ n (truncate w.ty (drive ρ w.driver)))

theorem one_wire (i : Inst) {Γ : Ctx} {ρ : Env} {t : Ty}
    (m : Models Γ ρ) (ok : infer CAbi.noImports Γ i = some t) :
    truncate t (drive ρ (Target.gate i)) = run CAbi.noCalls ρ i := by
  have same : drive ρ (Target.gate i) = run CAbi.noCalls ρ i := by
    cases i <;> rfl
  rw [same]
  exact truncation (infer_sound CAbi.closed m i ok)

/-- The list of drivers is exactly the combinational program. Truncating
    every driven wire to its printed width leaves its checked value intact. -/
theorem typed_wires (code : List Inst) {n : Nat} {Γ Δ : Ctx}
    (ok : check CAbi.noImports code n Γ = some Δ) :
    ∃ gates, circuit code n Γ = some gates ∧
      gates.map Wire.driver = code.map Target.gate ∧
      ∀ ρ, Models Γ ρ → simulate gates n ρ = execute CAbi.noCalls code n ρ := by
  induction code generalizing n Γ with
  | nil => exact ⟨[], rfl, rfl, fun _ _ => rfl⟩
  | cons i rest ih =>
    cases h : infer CAbi.noImports Γ i with
    | none => simp [check, h] at ok
    | some t =>
      obtain ⟨tail, built, erased, correct⟩ :=
        ih (n := n+1) (Γ := put Γ n (some t)) (by simpa [check, h] using ok)
      refine ⟨⟨t, Target.gate i⟩ :: tail, by simp [circuit, h, built], ?_, ?_⟩
      · simp only [List.map_cons, erased]
      · intro ρ m
        simp only [simulate, one_wire i m h, execute]
        apply correct
        exact check_sound CAbi.closed [i] m (by simp [check, h])

def rtl (types : List Ty) (code : List Inst) (r : Nat) (out : Ty) (ρ : Env) : Option W := do
  let gates ← circuit code types.length (CAbi.context types)
  return truncate out (simulate gates types.length ρ r)

theorem rtl_checked {types : List Ty} {code : List Inst} {r : Nat} {out : Ty} {Δ : Ctx} {ρ : Env}
    (m : Models (CAbi.context types) ρ)
    (ok : check CAbi.noImports code types.length (CAbi.context types) = some Δ)
    (ret : Δ r = some out) :
    rtl types code r out ρ = some (Target.comb (code.map Target.gate) types.length ρ r) := by
  obtain ⟨gates, built, _, correct⟩ := typed_wires code ok
  rw [Target.comb_correct code types.length ρ CAbi.noCalls (Bytes.local_code ok)]
  simp [rtl, built, correct ρ m, truncation (valid_output CAbi.closed code m ok ret)]

/-! The initial expansion materializes a comparison as zero or one.
    Turing SASS inspection found redundant predicates for conditionals
    and a serialized branch and trap for each Bool parameter. Model the
    transformations before spelling the tokens. Only pure, register-only
    instructions participate in the backward slice. -/

inductive Alu where | add | sub | mul | band | bor | bxor
inductive Test where | eq | ne | lt | le | gt | ge
inductive Arg where
  | reg (i : Nat)
  | imm (v : W)

inductive P where
  | mov (dst : Nat) (v : W)
  | calc (op : Alu) (dst a b : Nat)
  | mad (dst a b c : Nat)
  | extreme (low : Bool) (dst a b : Nat)
  | setp (op : Test) (a : Nat) (b : Arg)
  | selp (dst : Nat) (yes no : Arg)

def compareCode (op : Test) (dst a b : Nat) : List P :=
  [.setp op a (.reg b), .selp dst (.imm 1) (.imm 0)]

def expand (dst : Nat) : Inst → List P
  | .word v => [.mov dst v]
  | .boolean b => [.mov dst (bit b)]
  | .binary op a b =>
    match op with
    | .add => [.calc .add dst a b]
    | .sub => [.calc .sub dst a b]
    | .mul => [.calc .mul dst a b]
    | .band => [.calc .band dst a b]
    | .bor => [.calc .bor dst a b]
    | .bxor => [.calc .bxor dst a b]
    | .eq => compareCode .eq dst a b
    | .ne => compareCode .ne dst a b
    | .lt => compareCode .lt dst a b
    | .le => compareCode .le dst a b
    | .gt => compareCode .gt dst a b
    | .ge => compareCode .ge dst a b
  | .select c y n => [.setp .eq c (.imm 1), .selp dst (.reg y) (.reg n)]
  | .call .. => []

def program : List Inst → Nat → List P
  | [], _ => []
  | i :: rest, n => expand n i ++ program rest (n+1)

def Alu.name : Alu → Parts
  | .add => [lit "add", lit ".", lit "u", num 32]
  | .sub => [lit "sub", lit ".", lit "u", num 32]
  | .mul => [lit "mul", lit ".", lit "lo", lit ".", lit "u", num 32]
  | .band => [lit "and", lit ".", lit "b", num 32]
  | .bor => [lit "or", lit ".", lit "b", num 32]
  | .bxor => [lit "xor", lit ".", lit "b", num 32]

def Test.name : Test → Parts
  | .eq => [lit "setp", lit ".", lit "eq", lit ".", lit "u", num 32]
  | .ne => [lit "setp", lit ".", lit "ne", lit ".", lit "u", num 32]
  | .lt => [lit "setp", lit ".", lit "lt", lit ".", lit "u", num 32]
  | .le => [lit "setp", lit ".", lit "le", lit ".", lit "u", num 32]
  | .gt => [lit "setp", lit ".", lit "gt", lit ".", lit "u", num 32]
  | .ge => [lit "setp", lit ".", lit "ge", lit ".", lit "u", num 32]

def reg (i : Nat) : Parts := [lit "%"] ++ wire i
def Arg.text : Arg → Parts
  | .reg i => [lit "%"] ++ wire i
  | .imm v => [num v.toNat]

def P.line : P → Parts
  | .mov dst x => [lit " ", lit " ", lit "mov", lit ".", lit "u", num 32, lit " "] ++ reg dst ++
    [lit ",", lit " "] ++ [num x.toNat] ++ [lit ";", lit "\n"]
  | .calc op dst a b =>
    [lit " ", lit " "] ++ op.name ++ [lit " "] ++ reg dst ++ [lit ",", lit " "] ++ reg a ++
      [lit ",", lit " "] ++ reg b ++ [lit ";", lit "\n"]
  | .mad dst a b c =>
    [lit " ", lit " ", lit "mad", lit ".", lit "lo", lit ".", lit "u", num 32, lit " "] ++ reg dst ++
      [lit ",", lit " "] ++ reg a ++ [lit ",", lit " "] ++ reg b ++
      [lit ",", lit " "] ++ reg c ++ [lit ";", lit "\n"]
  | .extreme low dst a b =>
    [lit " ", lit " ", lit (if low then "min" else "max"), lit ".", lit "u", num 32, lit " "] ++
      reg dst ++ [lit ",", lit " "] ++ reg a ++ [lit ",", lit " "] ++ reg b ++ [lit ";", lit "\n"]
  | .setp op a b =>
    [lit " ", lit " "] ++ op.name ++ [lit " ", lit "%", lit "p", lit ",", lit " "] ++ reg a ++
      [lit ",", lit " "] ++ b.text ++ [lit ";", lit "\n"]
  | .selp dst y n =>
    [lit " ", lit " ", lit "selp", lit ".", lit "b", num 32, lit " "] ++ reg dst ++
      [lit ",", lit " "] ++ y.text ++ [lit ",", lit " "] ++ n.text ++
      [lit ",", lit " ", lit "%", lit "p", lit ";", lit "\n"]

/-! Fuse neighboring instructions without assuming that a temporary has
    only one consumer. Keep its definition until the backward slice. -/

def choose (op : Test) (a b dst y n : Nat) : P :=
  let plain := P.selp dst (.reg y) (.reg n)
  if y = a ∧ n = b then
    match op with
    | .lt | .le => .extreme true dst a b
    | .gt | .ge => .extreme false dst a b
    | _ => plain
  else if y = b ∧ n = a then
    match op with
    | .lt | .le => .extreme false dst b a
    | .gt | .ge => .extreme true dst b a
    | _ => plain
  else plain

def fuse : P → List P → List P
  | i@(.selp tmp (.imm y) (.imm n)), j@(.setp .eq t (.imm k)) :: tail =>
    if t = tmp ∧ y = 1 ∧ n = 0 ∧ k = 1 then i :: tail else i :: j :: tail
  | i@(.calc .mul tmp a b), j@(.calc .add dst x y) :: tail =>
    if a ≠ tmp ∧ b ≠ tmp ∧ x ≠ y then
      if x = tmp then i :: .mad dst a b y :: tail
      else if y = tmp then i :: .mad dst a b x :: tail
      else i :: j :: tail
    else i :: j :: tail
  | i@(.setp cmp a (.reg b)), j@(.selp tmp (.imm _) (.imm _)) ::
      k@(.selp dst (.reg y) (.reg n)) :: tail =>
    if a ≠ tmp ∧ b ≠ tmp then i :: j :: choose cmp a b dst y n :: tail
    else i :: j :: k :: tail
  | i, tail => i :: tail

def Arg.inputs : Arg → List Nat
  | .reg i => [i]
  | .imm _ => []

def P.inputs : P → List Nat
  | .mov .. => []
  | .calc _ _ a b | .extreme _ _ a b => [a, b]
  | .mad _ a b c => [a, b, c]
  | .setp _ a b => a :: b.inputs
  | .selp _ a b => a.inputs ++ b.inputs

structure Demand where
  regs : List Nat
  pred : Bool

def Demand.needs (d : Demand) : P → Bool
  | .setp .. => d.pred
  | .mov dst _ | .calc _ dst .. | .mad dst .. | .extreme _ dst .. | .selp dst .. =>
    d.regs.contains dst

/-- Register names are single-assignment. Keeping older demands in the
    list is also sound on arbitrary register files. The predicate is reused. -/
def Demand.before (d : Demand) (i : P) : Demand :=
  ⟨i.inputs ++ d.regs,
    match i with
    | .setp .. => false
    | .selp .. => true
    | _ => d.pred⟩

structure Schedule where
  body : List P
  demand : Demand

def slice (r : Nat) : List P → Schedule
  | [] => ⟨[], [r], false⟩
  | i :: tail =>
    let s := slice r tail
    if s.demand.needs i then ⟨i :: s.body, s.demand.before i⟩ else s

def schedule (body : List P) (r : Nat) : Schedule :=
  slice r (body.foldr fuse [])

def rowStride (i : Nat) := 4 * i

def boolRows (types : List Ty) : List Nat :=
  (List.range types.length).filter fun i => types[i]? == some .bit

def inputRows (types : List Ty) (d : Demand) : List Nat :=
  (List.range types.length).filter fun i => types[i]? == some .bit || d.regs.contains i

/-- A single guard for the entire image lengthened live ranges in T4
    measurements. Group four Boolean loads per guard. Keep the original
    row order and check the final partial group before the store. -/
inductive Access where
  | read (row : Nat)
  | guard (rows : List Nat)

def plan (types : List Ty) : List Nat → List Nat → List Access
  | pending, [] => if pending.isEmpty then [] else [.guard pending]
  | pending, i :: rest =>
    .read i ::
    (if types[i]? == some .bit then
      let group := pending ++ [i]
      if group.length = 4 then .guard group :: plan types [] rest
      else plan types group rest
    else plan types pending rest)

def parameter (i : Nat) : Parts :=
  (if i = 0 then [] else
    [lit " ", lit " ", lit "mad", lit ".", lit "wide", lit ".", lit "u", num 32, lit " ", lit "%",
      lit "addr", lit ",", lit " ", lit "%", lit "n", lit ",", lit " ", num (rowStride i),
      lit ",", lit " ", lit "%", lit "in", lit ";", lit "\n"]) ++
  [lit " ", lit " ", lit "ld", lit ".", lit "global", lit ".", lit "u", num 32, lit " "] ++ reg i ++
    [lit ",", lit " ", lit "[", lit "%", lit (if i = 0 then "in" else "addr"),
      lit "]", lit ";", lit "\n"]

def temp : Parts := [lit "%", lit "t"]

def accumulate (left : Parts) (j : Nat) : Parts :=
  [lit " ", lit " ", lit "or", lit ".", lit "b", num 32, lit " "] ++ temp ++
    [lit ",", lit " "] ++ left ++ [lit ",", lit " "] ++ reg j ++ [lit ";", lit "\n"]

def trapIfInvalid (src : Parts) : Parts :=
  [lit " ", lit " "] ++ Test.gt.name ++ [lit " ", lit "%", lit "p", lit ",", lit " "] ++ src ++
    [lit ",", lit " ", num 1, lit ";", lit "\n",
     lit " ", lit " ", lit "@", lit "%", lit "p", lit " ", lit "trap", lit ";", lit "\n"]

/-- After lane addressing, %t is free for a bitwise union. A single Bool
    can be checked directly. No guard is needed for an empty set. -/
def guardRows : List Nat → Parts
  | [] => []
  | [i] => trapIfInvalid (reg i)
  | i :: j :: rest =>
    accumulate (reg i) j ++ rest.flatMap (accumulate temp) ++ trapIfInvalid temp

def Access.line : Access → Parts
  | .read i => parameter i
  | .guard rows => guardRows rows

def loadBase : Parts :=
  [lit " ", lit " ", lit "ld", lit ".", lit "param", lit ".", lit "u", num 64, lit " ", lit "%",
    lit "in", lit ",", lit " ", lit "[", lit "inputs", lit "]", lit ";", lit "\n",
   lit " ", lit " ", lit "mad", lit ".", lit "wide", lit ".", lit "u", num 32, lit " ", lit "%",
    lit "in", lit ",", lit " ", lit "%", lit "t", lit ",", lit " ", num 4, lit ",", lit " ",
    lit "%", lit "in", lit ";", lit "\n"]

def parameters (types : List Ty) (d : Demand) : Parts :=
  let rows := inputRows types d
  (if rows.isEmpty then [] else loadBase) ++ (plan types [] rows).flatMap Access.line

def ptxFile (label : List Nat) (types : List Ty) (slots : Nat) (body : List P) (r : Nat) : Parts :=
  let s := schedule body r
  List.flatten [
    [lit ".", lit "version", lit " ", num 7, lit ".", num 0, lit "\n",
      lit ".", lit "target", lit " ", lit "sm_", num 70, lit "\n",
      lit ".", lit "address_size", lit " ", num 64, lit "\n",
      lit ".", lit "visible", lit " ", lit ".", lit "entry", lit " "],
    symbol label,
    [lit "(", lit "\n"],
    [lit " ", lit " ", lit ".", lit "param", lit " ", lit ".", lit "u", num 64, lit " ",
      lit "inputs", lit ",", lit "\n",
      lit " ", lit " ", lit ".", lit "param", lit " ", lit ".", lit "u", num 64, lit " ",
        lit "outputs", lit ",", lit "\n",
      lit " ", lit " ", lit ".", lit "param", lit " ", lit ".", lit "u", num 32, lit " ",
        lit "count", lit "\n",
      lit ")", lit "{", lit "\n"],
    [lit " ", lit " ", lit ".", lit "reg", lit " ", lit ".", lit "b", num 32, lit " ", lit "%",
      lit "v", lit "<"],
    [num slots],
    [lit ">", lit ";", lit "\n"],
    [lit " ", lit " ", lit ".", lit "reg", lit " ", lit ".", lit "pred", lit " ", lit "%", lit "p",
      lit ";", lit "\n",
      lit " ", lit " ", lit ".", lit "reg", lit " ", lit ".", lit "b", num 32, lit " ", lit "%",
        lit "t", lit ",", lit " ", lit "%", lit "b", lit ",", lit " ", lit "%", lit "w", lit ",",
        lit " ", lit "%", lit "n", lit ";", lit "\n",
      lit " ", lit " ", lit ".", lit "reg", lit " ", lit ".", lit "b", num 64, lit " ", lit "%",
        lit "in", lit ",", lit " ", lit "%", lit "out", lit ",", lit " ", lit "%", lit "i", lit ",",
        lit " ", lit "%", lit "addr", lit ",", lit " ", lit "%", lit "size", lit ";", lit "\n"],
    [lit " ", lit " ", lit "ld", lit ".", lit "param", lit ".", lit "u", num 32, lit " ", lit "%",
      lit "n", lit ",", lit " ", lit "[", lit "count", lit "]", lit ";", lit "\n",
      lit " ", lit " ", lit "mov", lit ".", lit "u", num 32, lit " ", lit "%", lit "t", lit ",",
        lit " ", lit "%", lit "tid", lit ".", lit "x", lit ";", lit "\n",
      lit " ", lit " ", lit "mov", lit ".", lit "u", num 32, lit " ", lit "%", lit "b", lit ",",
        lit " ", lit "%", lit "ctaid", lit ".", lit "x", lit ";", lit "\n",
      lit " ", lit " ", lit "mov", lit ".", lit "u", num 32, lit " ", lit "%", lit "w", lit ",",
        lit " ", lit "%", lit "ntid", lit ".", lit "x", lit ";", lit "\n"],
    [lit " ", lit " ", lit "cvt", lit ".", lit "u", num 64, lit ".", lit "u", num 32, lit " ",
      lit "%", lit "i", lit ",", lit " ", lit "%", lit "t", lit ";", lit "\n",
      lit " ", lit " ", lit "mad", lit ".", lit "wide", lit ".", lit "u", num 32, lit " ", lit "%",
        lit "i", lit ",", lit " ", lit "%", lit "b", lit ",", lit " ", lit "%", lit "w", lit ",",
        lit " ", lit "%", lit "i", lit ";", lit "\n",
      lit " ", lit " ", lit "cvt", lit ".", lit "u", num 64, lit ".", lit "u", num 32, lit " ",
        lit "%", lit "size", lit ",", lit " ", lit "%", lit "n", lit ";", lit "\n",
      lit " ", lit " ", lit "setp", lit ".", lit "ge", lit ".", lit "u", num 64, lit " ", lit "%",
        lit "p", lit ",", lit " ", lit "%", lit "i", lit ",", lit " ", lit "%", lit "size", lit ";",
        lit "\n",
      lit " ", lit " ", lit "@", lit "%", lit "p", lit " ", lit "bra", lit " ", lit "DONE", lit ";",
        lit "\n"],
    [lit " ", lit " ", lit "ld", lit ".", lit "param", lit ".", lit "u", num 64, lit " ", lit "%",
        lit "out", lit ",", lit " ", lit "[", lit "outputs", lit "]", lit ";", lit "\n",
      lit " ", lit " ", lit "cvt", lit ".", lit "u", num 32, lit ".", lit "u", num 64, lit " ",
        lit "%", lit "t", lit ",", lit " ", lit "%", lit "i", lit ";", lit "\n",
      lit " ", lit " ", lit "mad", lit ".", lit "wide", lit ".", lit "u", num 32, lit " ", lit "%",
        lit "out", lit ",", lit " ", lit "%", lit "t", lit ",", lit " ", num 4, lit ",", lit " ",
        lit "%", lit "out", lit ";", lit "\n"],
    parameters types s.demand,
    s.body.flatMap P.line,
    [lit " ", lit " ", lit "st", lit ".", lit "global", lit ".", lit "u", num 32, lit " ", lit "[",
      lit "%", lit "out", lit "]", lit ",", lit " "],
    reg r,
    [lit ";", lit "\n",
      lit "DONE", lit ":", lit "\n",
      lit " ", lit " ", lit "ret", lit ";", lit "\n",
      lit "}", lit "\n"]
  ]

/-- The output occupies a full 32-bit slot for either source type. -/
def ptxParts (label : List Nat) (types : List Ty) (code : List Inst) (r : Nat) (_out : Ty) : Parts :=
  if code.all Target.localInst then
    ptxFile label types (types.length + code.length) (program code types.length) r
  else []

def ptx (label : List Nat) (types : List Ty) (code : List Inst) (r : Nat) (out : Ty) : String :=
  render (ptxParts label types code r out)

def ptxBytes (label : List Nat) (types : List Ty) (code : List Inst) (r : Nat) (out : Ty) :=
  CAbi.utf8 (ptx label types code r out)

def Alu.eval (x y : W) : Alu → W
  | .add => x + y | .sub => x - y | .mul => x * y
  | .band => x &&& y | .bor => x ||| y | .bxor => x ^^^ y

def Test.eval (x y : W) : Test → Bool
  | .eq => x == y | .ne => x != y
  | .lt => decide (x < y) | .le => decide (x ≤ y)
  | .gt => decide (x > y) | .ge => decide (x ≥ y)

def Arg.read (ρ : Env) : Arg → W
  | .reg i => ρ i
  | .imm v => v

structure Lane where
  regs : Env
  predicate : Bool

def step (lane : Lane) : P → Lane
  | .mov dst x => {lane with regs := put lane.regs dst x}
  | .calc op dst a b =>
    {lane with regs := put lane.regs dst (op.eval (lane.regs a) (lane.regs b))}
  | .mad dst a b c =>
    {lane with regs := put lane.regs dst (lane.regs a * lane.regs b + lane.regs c)}
  | .extreme low dst a b =>
    let x := lane.regs a
    let y := lane.regs b
    let v := if low then (if x < y then x else y) else (if x > y then x else y)
    {lane with regs := put lane.regs dst v}
  | .setp op a b => {lane with predicate := op.eval (lane.regs a) (b.read lane.regs)}
  | .selp dst y n =>
    {lane with regs := put lane.regs dst (if lane.predicate then y.read lane.regs else n.read lane.regs)}

theorem expansion (i : Inst) (dst : Nat) (lane : Lane) (localCode : Target.localInst i) :
    ((expand dst i).foldl step lane).regs =
      put lane.regs dst (run CAbi.noCalls lane.regs i) := by
  cases i with
  | call => contradiction
  | binary op a b => cases op <;> rfl
  | select => simp [expand, step, Test.eval, Arg.read, run]
  | _ => rfl

theorem ptx_correct (code : List Inst) (n : Nat) (lane : Lane)
    (localCode : code.all Target.localInst) :
    ((program code n).foldl step lane).regs = execute CAbi.noCalls code n lane.regs := by
  induction code generalizing n lane with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at localCode
    rw [program, List.foldl_append, ih _ _ localCode.2, expansion _ _ _ localCode.1, execute]

theorem choose_correct (op : Test) (a b dst y n : Nat) (lane : Lane)
    (valid : lane.predicate = op.eval (lane.regs a) (lane.regs b)) :
    step lane (choose op a b dst y n) = step lane (.selp dst (.reg y) (.reg n)) := by
  unfold choose
  split
  · next h =>
      obtain ⟨rfl, rfl⟩ := h
      cases op <;> simp [step, Arg.read, valid, Test.eval] <;> grind
  · split
    · next h =>
        obtain ⟨rfl, rfl⟩ := h
        cases op <;> simp [step, Arg.read, valid, Test.eval] <;> grind
    · rfl

theorem fuse_correct (i : P) (tail : List P) (lane : Lane) :
    (fuse i tail).foldl step lane = tail.foldl step (step lane i) := by
  unfold fuse
  split
  · split
    · next h =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        cases p : lane.predicate <;> simp [step, Test.eval, Arg.read, p, put]
    · rfl
  · split
    · next h =>
        obtain ⟨ha, hb, hxy⟩ := h
        split
        · next eq =>
            subst_vars
            simp [step, Alu.eval, put, ha, hb, Ne.symm hxy]
        · split
          · next eq =>
              subst_vars
              simp [step, Alu.eval, put, ha, hb, hxy, BitVec.add_comm]
          · rfl
    · rfl
  · split
    · next h =>
        simp only [List.foldl_cons]
        rw [choose_correct]
        simp [step, Arg.read, put, h.1, h.2]
    · rfl
  · rfl

theorem combined (body : List P) (lane : Lane) :
    (body.foldr fuse []).foldl step lane = body.foldl step lane := by
  induction body generalizing lane with
  | nil => rfl
  | cons i rest ih => rw [List.foldr_cons, fuse_correct, ih, List.foldl_cons]

/-- Two machines may disagree on discarded inputs and temporary registers. -/
def Live (d : Demand) (x y : Lane) : Prop :=
  (∀ j ∈ d.regs, x.regs j = y.regs j) ∧ (d.pred → x.predicate = y.predicate)

theorem live_arg (u v : Env) (a : Arg) (h : ∀ j ∈ a.inputs, u j = v j) :
    a.read u = a.read v := by
  cases a with
  | imm => rfl
  | reg i => exact h i (by simp [Arg.inputs])

theorem live_put {d : Demand} {x y : Lane} (h : Live d x y) (i : Nat)
    (u v : W) (e : u = v) :
    Live d {x with regs := put x.regs i u} {y with regs := put y.regs i v} := by
  exact ⟨fun j hj => by simp [put, e, h.1 j hj], h.2⟩

theorem keep (d : Demand) (i : P) (x y : Lane) (h : Live (d.before i) x y) :
    Live d (step x i) (step y i) := by
  have old : ∀ j ∈ d.regs, x.regs j = y.regs j :=
    fun j hj => h.1 j (List.mem_append_right _ hj)
  have args : ∀ j ∈ i.inputs, x.regs j = y.regs j :=
    fun j hj => h.1 j (List.mem_append_left _ hj)
  cases i with
  | setp op a b =>
    have left := args a (List.mem_cons_self ..)
    have right := live_arg _ _ b (fun j hj => args j (List.mem_cons_of_mem _ hj))
    exact ⟨old, fun _ => by simp [step, left, right]⟩
  | selp dst a b =>
    have left := live_arg _ _ a (fun j hj => args j (List.mem_append_left _ hj))
    have right := live_arg _ _ b (fun j hj => args j (List.mem_append_right _ hj))
    have pred := h.2 rfl
    exact live_put ⟨old, fun _ => pred⟩ _ _ _ (by simp [left, right, pred])
  | mov dst v => exact live_put ⟨old, h.2⟩ _ _ _ rfl
  | _ =>
    apply live_put ⟨old, h.2⟩
    simp [P.inputs] at args
    simp [args]

theorem discard (d : Demand) (i : P) (x y : Lane) (h : Live d x y) (dead : ¬ d.needs i) :
    Live d x (step y i) := by
  cases i <;> simp [Live, Demand.needs, step, put] at * <;> grind

theorem sliced (body : List P) (r : Nat) (x y : Lane)
    (h : Live (slice r body).demand x y) :
    ((slice r body).body.foldl step x).regs r = (body.foldl step y).regs r := by
  induction body generalizing x y with
  | nil => exact h.1 r (List.mem_singleton_self _)
  | cons i rest ih =>
    simp only [slice] at h ⊢
    split at h <;> rename_i cond <;> simp only [cond, ↓reduceIte, List.foldl_cons]
    · exact ih _ _ (keep _ _ _ _ h)
    · exact ih _ _ (discard _ _ _ _ h cond)

theorem scheduled (body : List P) (r : Nat) (x y : Lane)
    (h : Live (schedule body r).demand x y) :
    ((schedule body r).body.foldl step x).regs r = (body.foldl step y).regs r := by
  exact (sliced _ r x y h).trans (congrArg (fun l => l.regs r) (combined body y))

/-! The C decomposition reuses the target-independent operation symbols.
    Its rendering is equal to the existing C ABI printer on every input. -/

def cOperand (i : Nat) : Parts := [lit "stv_"] ++ [num i]

def cDiscard (i : Nat) : Parts :=
  [lit " ", lit " ", lit "(", lit "void", lit ")"] ++ cOperand i ++ [lit ";", lit "\n"]

def cAssign (i : Nat) (expr : Parts) : Parts :=
  [lit " ", lit " ", lit "uint", num 32, lit "_t", lit " "] ++ cOperand i ++
    [lit " ", lit "=", lit " "] ++ expr ++ [lit ";", lit "\n"] ++ cDiscard i

def cFinish (i : Nat) : Parts :=
  [lit " ", lit " ", lit "return", lit " "] ++ cOperand i ++ [lit ";", lit "\n",
  lit "}", lit "\n"]

def cRhs : Inst → Parts
  | .word v => [num v.toNat] ++ [lit "u"]
  | .boolean b => [num (bit b).toNat] ++ [lit "u"]
  | .binary op a b => cOperand a ++ [lit " "] ++ opSigns op ++ [lit " "] ++ cOperand b
  | .select c a b => cOperand c ++ [lit " ", lit "?", lit " "] ++ cOperand a ++
    [lit " ", lit ":", lit " "] ++ cOperand b
  | .call .. => [lit "#", lit "error", lit " ", lit "unresolved", lit " ", lit "call"]

def cNumbered : List Inst → Nat → Nat → Parts
  | [], _, r => cFinish r
  | i :: rest, n, r => cAssign n (cRhs i) ++ cNumbered rest (n+1) r

def cParams : List Nat → Parts
  | [] => []
  | [i] => [lit "uint", num 32, lit "_t", lit " "] ++ cOperand i
  | i :: j :: rest => [lit "uint", num 32, lit "_t", lit " "] ++ cOperand i ++ [lit ",", lit " "] ++
    cParams (j :: rest)

def cSignature (types : List Ty) : Parts :=
  if types.isEmpty then [lit "void"] else cParams (List.range types.length)

def cPrepare : List Ty → Nat → Parts
  | [], _ => []
  | t :: rest, n =>
    (match t with
     | .word => []
     | .bit => [lit " ", lit " "] ++ cOperand n ++ [lit " ", lit "=", lit " "] ++ cOperand n ++
       [lit " ", lit "!", lit "=", lit " ", num 0, lit "u", lit ";", lit "\n"]) ++
    cDiscard n ++ cPrepare rest (n+1)

def cIncludes : Parts :=
  [lit "#", lit "include", lit " ", lit "<", lit "stdint", lit ".", lit "h", lit ">", lit "\n",
    lit "#", lit "include", lit " ", lit "<", lit "limits", lit ".", lit "h", lit ">", lit "\n"]

def cAssert : Parts :=
  [lit "_Static_assert", lit "(", lit "CHAR_BIT", lit " ", lit "=", lit "=", lit " ", num 8,
    lit " ", lit "&", lit "&", lit " ", lit "UINT_MAX", lit " ", lit "=", lit "=",
    lit " ", num 4294967295, lit "u", lit " ", lit "&", lit "&", lit " ", lit "sizeof", lit "(",
    lit "uint", num 32, lit "_t", lit ")", lit " ", lit "=", lit "=", lit " ", num 4, lit ",",
    lit " ", lit "\"", num 32, lit "-", lit "bit", lit " ", lit "ABI", lit " ", lit "required",
    lit "\"", lit ")", lit ";", lit "\n"]

def cHeader (label : List Nat) (types : List Ty) : Parts :=
  cIncludes ++ cAssert ++
  [lit "#", lit "ifdef", lit " "] ++ symbol label ++
    [lit "\n", lit "#", lit "error", lit " ", lit "export", lit " ", lit "macro", lit " ",
    lit "collision", lit "\n",
    lit "#", lit "endif", lit "\n",
    lit "\n"] ++
  [lit "uint", num 32, lit "_t", lit " "] ++ symbol label ++ [lit "("] ++ cSignature types ++
    [lit ")", lit " ", lit "{", lit "\n"] ++ cPrepare types 0

def cParts (label : List Nat) (types : List Ty) (code : List Inst) (r : Nat) (_out : Ty) : Parts :=
  cHeader label types ++ cNumbered code types.length r

theorem c_operand (i : Nat) : render (cOperand i) = CAbi.operand i := by
  rw [cOperand, render_append, render_num]
  rfl

theorem c_discard (i : Nat) : render (cDiscard i) = CAbi.discard i := by
  simp only [cDiscard, render_append, c_operand]
  rfl

theorem c_assign (i : Nat) (expr : Parts) :
    render (cAssign i expr) = CAbi.assign i (render expr) := by
  simp only [cAssign, render_append, c_operand, c_discard]
  rfl

theorem c_rhs (i : Inst) : render (cRhs i) = CAbi.rhsText i := by
  cases i <;> simp only [cRhs, render_append, render_num, render_op, c_operand] <;> rfl

theorem c_numbered (code : List Inst) (n r : Nat) :
    render (cNumbered code n r) = CAbi.numbered code n r := by
  induction code generalizing n with
  | nil =>
    simp only [cNumbered, cFinish, render_append, c_operand]
    rfl
  | cons i rest ih =>
    rw [cNumbered, render_append, c_assign, c_rhs, ih, CAbi.numbered]

theorem c_params (ids : List Nat) :
    render (cParams ids) = String.intercalate ", " (ids.map (fun i => "uint32_t " ++ CAbi.operand i)) := by
  induction ids with
  | nil => rfl
  | cons i rest ih =>
    cases rest with
    | nil =>
      simp only [cParams, render_append, c_operand, List.map_cons, List.map_nil, String.intercalate_singleton]
      rfl
    | cons j tail =>
      rw [cParams, render_append, render_append, render_append, c_operand, ih,
          List.map_cons, List.map_cons, List.map_cons, String.intercalate_cons_cons]
      rfl

theorem c_signature (types : List Ty) : render (cSignature types) = CAbi.signature types := by
  unfold cSignature CAbi.signature
  split
  · rfl
  · exact c_params _

theorem c_prepare (types : List Ty) (n : Nat) : render (cPrepare types n) = CAbi.prepare types n := by
  induction types generalizing n with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp only [cPrepare, render_append, c_discard, c_operand, ih, CAbi.prepare] <;> rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem c_header (label : List Nat) (types : List Ty) :
    render (cHeader label types) = CAbi.header (CAbi.name label) types := by
  simp only [cHeader, render_append, render_symbol, c_signature, c_prepare]
  rfl

theorem c_exact (label : List Nat) (types : List Ty) (code : List Inst) (r : Nat) (out : Ty) :
    render (cParts label types code r out) = CAbi.text (CAbi.name label) types code r := by
  rw [cParts, render_append, c_header, c_numbered, CAbi.text]

/-! Address arithmetic and the input checks in the fixed PTX prologue. -/

def rowOffset (row count lane : Nat) := rowStride lane + count * rowStride row

theorem offset_exact (row count lane : Nat) :
    rowOffset row count lane = 4 * (row*count + lane) := by
  rw [rowOffset, rowStride, rowStride, Nat.mul_add, Nat.mul_comm count (4*row),
      Nat.mul_assoc 4 row count, Nat.add_comm]

theorem offset_safe {row count lane arity : Nat} (i : row < arity) (j : lane < count)
    (arityLimit : arity ≤ 2^20) (countLimit : count < 2^32) :
    rowStride row < 2^32 ∧ rowOffset row count lane + 3 < 4 * (arity * count) ∧
      rowOffset row count lane + 3 < 2^64 := by
  have size : 4 * (arity * count) < 2^64 := by
    have := Nat.mul_le_mul_right count arityLimit
    omega
  rw [offset_exact]
  exact ⟨by unfold rowStride; omega, Batch.soa_bound i j size⟩

/-- The output lane index is formed by a wide multiply-add. -/
theorem lane_safe {block width thread : Nat} (b : block < 2^32)
    (w : width < 2^32) (t : thread < width) : block*width + thread < 2^64 := by
  have : (block+1)*width ≤ 2^32 * width := Nat.mul_le_mul_right width b
  rw [Nat.succ_mul] at this
  omega

/-- Only surviving lanes are narrowed by cvt.u32.u64. The subsequent
    wide multiply-add therefore addresses the original word exactly. -/
theorem active_offset {lane count : Nat} (on : lane < count) (wide : count < 2^32) (row : Nat) :
    (lane % 2^32) * 4 + count * rowStride row = 4 * (row*count + lane) := by
  rw [Nat.mod_eq_of_lt (Nat.lt_trans on wide), Nat.mul_comm lane 4]
  exact offset_exact row count lane

theorem consecutive (row count lane : Nat) :
    rowOffset row count (lane+1) = rowOffset row count lane + 4 := by
  rw [offset_exact, offset_exact]
  omega

def load (arity count lane : Nat) (data scratch : Env) : Env := fun i =>
  if i < arity then data (rowOffset i count lane / 4) else scratch i

theorem load_agrees (types : List Ty) (count lane : Nat) (data scratch : Env) :
    CAbiBytes.Agree (CAbi.context types) (load types.length count lane data scratch)
      (Batch.column data count lane) := by
  intro i t typed
  have lt : i < types.length := (List.getElem?_eq_some_iff.mp typed).choose
  simp [load, lt, offset_exact, Batch.column]

def accepts : Ty → W → Bool
  | .word, _ => true
  | .bit, x => !(Test.gt.eval x 1)

theorem input_check (ty : Ty) (v : W) : accepts ty v ↔ Well ty v := by
  cases ty with
  | word => simp [accepts, Well]
  | bit =>
    change (!decide ((1 : W) < v)) = true ↔ v = 0 ∨ v = 1
    constructor
    · intro h
      simp at h
      have bound : v.toNat ≤ 1 := BitVec.le_def.mp h
      rcases (show v.toNat = 0 ∨ v.toNat = 1 by omega) with z | o
      · exact .inl (BitVec.eq_of_toNat_eq z)
      · exact .inr (BitVec.eq_of_toNat_eq o)
    · rintro (rfl | rfl) <;> decide

def ready : List Ty → Env → Bool
  | [], _ => true
  | ty :: ts, ρ => accepts ty (ρ 0) && ready ts (ρ ∘ Nat.succ)

theorem ready_iff (types : List Ty) (ρ : Env) :
    ready types ρ ↔ Models (CAbi.context types) ρ := by
  induction types generalizing ρ with
  | nil => simp [ready, Models, CAbi.context]
  | cons t ts ih =>
    rw [ready, Bool.and_eq_true, input_check, ih]
    constructor
    · rintro ⟨first, rest⟩ i u typed
      cases i with
      | zero =>
        simp [CAbi.context] at typed
        subst u
        exact first
      | succ i => exact rest i u typed
    · intro m
      exact ⟨m 0 t rfl, fun i u ok => m (i+1) u ok⟩

/-! For valid allocations, loading every tested Bool before a single trap
    is safe. No output is written by a failed lane. Host code must discard
    the entire launch on failure, as for per-argument traps. -/

theorem canonical_union (x y : W) :
    Well .bit (x ||| y) ↔ Well .bit x ∧ Well .bit y := by
  constructor
  · have canonical (w : W) : Well .bit w ↔ w.toNat ≤ 1 := by
      rw [← input_check]
      change (!decide ((1 : W) < w)) = true ↔ _
      simp [BitVec.le_def]
    rw [canonical, canonical, canonical, BitVec.toNat_or]
    exact fun h => ⟨Nat.le_trans Nat.left_le_or h, Nat.le_trans Nat.right_le_or h⟩
  · rintro ⟨hx, hy⟩
    simp only [Well] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [Well]

def unionRows (ρ : Env) (init : W) (rows : List Nat) :=
  rows.foldl (fun word i => word ||| ρ i) init

def checkedRows (ρ : Env) : List Nat → Bool
  | [] => true
  | [i] => accepts .bit (ρ i)
  | i :: j :: rest => accepts .bit (unionRows ρ (ρ i ||| ρ j) rest)

theorem union_valid (ρ : Env) (w : W) (rows : List Nat) :
    Well .bit (unionRows ρ w rows) ↔ Well .bit w ∧ ∀ i ∈ rows, Well .bit (ρ i) := by
  induction rows generalizing w with
  | nil => simp [unionRows]
  | cons i rest ih =>
    change Well .bit (unionRows ρ (w ||| ρ i) rest) ↔ _
    simp [ih, canonical_union, and_assoc]

theorem checked_rows (ρ : Env) (rows : List Nat) :
    checkedRows ρ rows ↔ ∀ i ∈ rows, Well .bit (ρ i) := by
  match rows with
  | [] => simp [checkedRows]
  | [_] => simp [checkedRows, input_check]
  | _ :: _ :: _ => simp [checkedRows, input_check, union_valid, canonical_union, and_assoc]

theorem bits (types : List Ty) (i : Nat) :
    i ∈ boolRows types ↔ CAbi.context types i = some .bit := by
  simp [boolRows, CAbi.context]
  exact fun typed => (List.getElem?_eq_some_iff.mp typed).choose

theorem all_checked (types : List Ty) (ρ : Env) :
    checkedRows ρ (boolRows types) ↔ Models (CAbi.context types) ρ := by
  rw [checked_rows]
  constructor
  · intro valid i ty h
    cases ty with
    | word => trivial
    | bit => exact valid i ((bits _ _).mpr h)
  · exact fun valid i h => valid i .bit ((bits _ _).mp h)

def readRows (types : List Ty) (d : Demand) (count lane : Nat) (data scratch : Env) : Env :=
  fun i => if (inputRows types d).contains i then data (rowOffset i count lane / 4) else scratch i

theorem live_load (types : List Ty) (d : Demand) (count lane : Nat) (data scratch : Env)
    (pred : Bool) : Live d ⟨readRows types d count lane data scratch, pred⟩
      ⟨load types.length count lane data scratch, pred⟩ := by
  exact ⟨fun i hi => by simp [readRows, inputRows, load, hi], fun _ => rfl⟩

theorem checks_preserved (types : List Ty) (d : Demand) (count lane : Nat) (data scratch : Env) :
    checkedRows (readRows types d count lane data scratch) (boolRows types) =
      ready types (load types.length count lane data scratch) := by
  apply Bool.eq_iff_iff.mpr
  rw [ready_iff, ← all_checked, checked_rows, checked_rows]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have ty : types[i]? = some .bit := (bits _ _).mp hi
  simp [readRows, inputRows, ty, load]

def Access.reads : Access → List Nat
  | .read i => [i]
  | .guard _ => []

def Access.checked : Access → List Nat
  | .read _ => []
  | .guard rows => rows

theorem plan_loads (types : List Ty) (pending rows : List Nat) :
    (plan types pending rows).flatMap Access.reads = rows := by
  induction rows generalizing pending with
  | nil => cases pending <;> simp [plan, Access.reads]
  | cons i rest ih =>
    rw [plan]
    split <;> simp [Access.reads, ih]
    split <;> simp [Access.reads, ih]

theorem plan_checked (types : List Ty) (pending rows : List Nat) :
    (plan types pending rows).flatMap Access.checked =
      pending ++ rows.filter (fun i => types[i]? == some .bit) := by
  induction rows generalizing pending with
  | nil => cases pending <;> simp [plan, Access.checked]
  | cons i rest ih =>
    rw [plan, List.filter_cons]
    split <;> simp [Access.checked, ih]
    split <;> simp [Access.checked, ih]

theorem plan_bounded (types : List Ty) (pending rows : List Nat) (small : pending.length < 4)
    (group : List Nat) (occurs : Access.guard group ∈ plan types pending rows) :
    0 < group.length ∧ group.length ≤ 4 := by
  induction rows generalizing pending with
  | nil =>
    cases pending <;> simp [plan] at occurs
    subst group
    simp at small ⊢
    omega
  | cons i rest ih =>
    rw [plan] at occurs
    rcases List.mem_cons.mp occurs with h | occurs
    · contradiction
    split at occurs
    · simp only [List.length_append, List.length_singleton] at occurs
      split at occurs
      · next full =>
          simp only [List.mem_cons, Access.guard.injEq] at occurs
          rcases occurs with eq | found
          · subst group
            simp [full]
          · exact ih [] (by decide) found
      · next h => exact ih (pending ++ [i]) (by simp; omega) occurs
    · exact ih _ small occurs

def Access.valid (ρ : Env) : Access → Bool
  | .read _ => true
  | .guard rows => checkedRows ρ rows

theorem guards_valid (ρ : Env) (work : List Access) :
    work.all (Access.valid ρ) = checkedRows ρ (work.flatMap Access.checked) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, checked_rows]
  constructor
  · intro passed i found
    obtain ⟨action, occurs, mem⟩ := List.mem_flatMap.mp found
    cases action with
    | read => contradiction
    | guard group => exact (checked_rows ρ group).mp (passed _ occurs) i mem
  · intro valid action occurs
    cases action with
    | read => rfl
    | guard group =>
      exact (checked_rows ρ group).mpr
        (fun i hi => valid i (List.mem_flatMap.mpr ⟨_, occurs, hi⟩))

theorem plan_valid (types : List Ty) (d : Demand) (ρ : Env) :
    (plan types [] (inputRows types d)).all (Access.valid ρ) = checkedRows ρ (boolRows types) := by
  rw [guards_valid, plan_checked, List.nil_append]
  simp only [inputRows, boolRows, List.filter_filter]
  congr 2
  funext i
  cases (types[i]? == some .bit) <;> simp

/-- Return none on a trap. Lanes beyond count return the old output cell
    without running the parameter checks. The entry predicate is arbitrary. -/
def runLane (types : List Ty) (code : List Inst) (r count lane : Nat)
    (data old scratch : Env) (predicate : Bool) : Option W :=
  if lane < count then
    let s := schedule (program code types.length) r
    let ρ := readRows types s.demand count lane data scratch
    if (plan types [] (inputRows types s.demand)).all (Access.valid ρ) then
      some ((s.body.foldl step ⟨ρ, predicate⟩).regs r)
    else none
  else some (old lane)

/-- The emitted register schedule and load set refine the original lane,
    including inactive, ill-typed and unobserved inputs. -/
theorem lane_refinement (types : List Ty) (code : List Inst) (r count lane : Nat)
    (data old scratch : Env) (predicate : Bool) :
    runLane types code r count lane data old scratch predicate =
  if lane < count then
    let ρ := load types.length count lane data scratch
    if ready types ρ then
      some (((program code types.length).foldl step ⟨ρ, predicate⟩).regs r)
    else none
  else some (old lane) := by
  simp only [runLane, plan_valid, checks_preserved]
  rw [scheduled _ r _ _ (live_load _ _ _ _ _ _ _)]

theorem inactive (types : List Ty) (code : List Inst) (r count lane : Nat)
    (data old scratch : Env) (predicate : Bool) (skip : count ≤ lane) :
    runLane types code r count lane data old scratch predicate =
      some (Batch.launch code types.length r count data old lane) := by
  rw [Batch.masked _ _ _ _ _ _ _ skip]
  simp [runLane, Nat.not_lt.mpr skip]

theorem entered (types : List Ty) (count lane : Nat) (data scratch : Env) :
    ready types (load types.length count lane data scratch) ↔
      Models (CAbi.context types) (Batch.column data count lane) := by
  rw [ready_iff]
  have same := load_agrees types count lane data scratch
  exact ⟨fun m i t h => (same i t h) ▸ m i t h,
    fun m i t h => (same i t h).symm ▸ m i t h⟩

theorem trapped (types : List Ty) (code : List Inst) (r count lane : Nat)
    (data old scratch : Env) (predicate : Bool) (active : lane < count) :
    runLane types code r count lane data old scratch predicate = none ↔
      ¬ Models (CAbi.context types) (Batch.column data count lane) := by
  simp [lane_refinement, active, entered]

theorem ptx_checked {types : List Ty} {code : List Inst} {r count lane : Nat}
    {data : Env} (old scratch : Env) (predicate : Bool) {out : Ty} {Δ : Ctx}
    (ok : check CAbi.noImports code types.length (CAbi.context types) = some Δ)
    (ret : Δ r = some out) (active : lane < count)
    (typed : Models (CAbi.context types) (Batch.column data count lane)) :
    runLane types code r count lane data old scratch predicate =
      some (Batch.launch code types.length r count data old lane) := by
  have good := (entered types count lane data scratch).mpr typed
  rw [Batch.active _ _ _ _ _ _ _ active]
  simp only [lane_refinement, active, ite_true, good, ptx_correct _ _ _ (Bytes.local_code ok)]
  exact congrArg some (CAbiBytes.result_agrees (load_agrees types count lane data scratch) ok ret)

/-! The common observation is the return word, serialized little-endian. -/

def Agreement (types : List Ty) (code : List Inst) (r : Nat) (out : Ty) (ρ : Env)
    (count lane : Nat) (data old scratch : Env) (pred : Bool)
    (host : Interop.Host σ) (calls : Interop.Local σ) (w : Interop.World σ) : Prop :=
  let result := Bytes.encode (execute CAbi.noCalls code types.length ρ r)
  (rtl types code r out ρ).map Bytes.encode = some result ∧
  (runLane types code r count lane data old scratch pred).map Bytes.encode = some result ∧
  CAbiBytes.output host calls w types code r out ρ = some result

theorem agreement {types : List Ty} {code : List Inst} {r : Nat} {out : Ty} {Δ : Ctx}
    (ok : check CAbi.noImports code types.length (CAbi.context types) = some Δ)
    (ret : Δ r = some out) (ρ : Env) (count lane : Nat) (data old scratch : Env)
    (pred : Bool) (host : Interop.Host σ) (calls : Interop.Local σ) (w : Interop.World σ)
    (valid : Models (CAbi.context types) ρ) (active : lane < count)
    (input : ∀ i < types.length, data (i*count + lane) = ρ i) :
    Agreement types code r out ρ count lane data old scratch pred host calls w := by
  have same : CAbiBytes.Agree (CAbi.context types) (Batch.column data count lane) ρ :=
    fun i _ typed => input i (List.getElem?_eq_some_iff.mp typed).choose
  have m : Models (CAbi.context types) (Batch.column data count lane)  :=
    fun i t h => (same i t h).symm ▸ valid i t h
  refine ⟨?_, ?_, CAbiBytes.c_result host calls w valid ok ret⟩
  · rw [rtl_checked valid ok ret, Target.comb_correct _ _ _ CAbi.noCalls (Bytes.local_code ok)]
    rfl
  · rw [ptx_checked old scratch pred ok ret active m,
      Batch.active _ _ _ _ _ _ _ active]
    exact congrArg (fun v => some (Bytes.encode v)) (CAbiBytes.result_agrees same ok ret)

def Files (label : List Nat) (types : List Ty) (code : List Inst) (r : Nat) (out : Ty)
    (v p c : Parts) : Prop :=
  CAbi.utf8 (render v) = verilogBytes label types code r out ∧
  CAbi.utf8 (render p) = ptxBytes label types code r out ∧
  CAbi.utf8 (render c) = CAbi.bytes (CAbi.name label) types code r

theorem files {label : List Nat} {types : List Ty} {code : List Inst} {r : Nat} {out : Ty}
    {v p c : Parts}
    (hv : verilogParts label types code r out = v)
    (hp : ptxParts label types code r out = p)
    (hc : cParts label types code r out = c) :
    Files label types code r out v p c := by
  subst v p c
  exact ⟨rfl, rfl, congrArg CAbi.utf8 (c_exact label types code r out)⟩

theorem validated {label : List Nat} {types : List Ty} {code : List Inst} {r : Nat} {out : Ty}
    {Δ : Ctx} {v p c : Parts}
    (hv : verilogParts label types code r out = v)
    (hp : ptxParts label types code r out = p)
    (hc : cParts label types code r out = c)
    (ok : check CAbi.noImports code types.length (CAbi.context types) = some Δ)
    (ret : Δ r = some out) :
    Files label types code r out v p c ∧
    ∀ (ρ : Env) (count lane : Nat) (data old scratch : Env) (pred : Bool)
      (host : Interop.Host σ) (calls : Interop.Local σ) (w : Interop.World σ),
      Models (CAbi.context types) ρ → lane < count →
      (∀ i < types.length, data (i*count + lane) = ρ i) →
      Agreement types code r out ρ count lane data old scratch pred host calls w :=
  ⟨files hv hp hc, agreement ok ret⟩

#print axioms typed_wires
#print axioms rtl_checked
#print axioms ptx_correct
#print axioms fuse_correct
#print axioms scheduled
#print axioms active_offset
#print axioms consecutive
#print axioms checks_preserved
#print axioms plan_loads
#print axioms plan_bounded
#print axioms plan_valid
#print axioms lane_refinement
#print axioms c_exact
#print axioms offset_safe
#print axioms lane_safe
#print axioms inactive
#print axioms trapped
#print axioms ptx_checked
#print axioms agreement
#print axioms validated
end Sator.TextBytes
