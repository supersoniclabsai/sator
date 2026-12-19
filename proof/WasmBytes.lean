import Wasm

/-!
The complete binary format of a single scalar export. Lengths and opcodes
are computed here from typed input. The decoder consumes only this subset.
-/
namespace Sator.WasmBytes
open Core Target

abbrev Data := List Nat

/-- Four continuation places, followed by one terminal digit. -/
def ucode : Nat → Nat → Data
  | 0, n => [n % 128]
  | k+1, n =>
    if n < 128 then [n]
    else (128 + n % 128) :: ucode k (n / 128)

def scode : Nat → Int → Data
  | 0, n => [(n % 128).toNat]
  | k+1, n =>
    if -64 ≤ n ∧ n < 64 then [(n % 128).toNat]
    else (128 + (n % 128).toNat) :: scode k (n / 128)

def uint (n : Nat) := ucode 4 n
def sint (w : W) := scode 4 w.toInt

def encode : Instr → Data
  | .const w => 0x41 :: sint w
  | .get i => 0x20 :: uint i
  | .set i => 0x21 :: uint i
  | .alu op => [Wasm.opcode op]
  | .select => [0x1b]

def guardBytes (i : Nat) : Data :=
  encode (.get i) ++ [0x41, 1, Wasm.opcode .gt, 0x04, 0x40, 0, 0x0b]

def prologue : List Ty → Nat → Data
  | [], _ => []
  | .word :: ts, i => prologue ts (i+1)
  | .bit :: ts, i => guardBytes i ++ prologue ts (i+1)

def instructions (code : List Inst) (n r : Nat) : List Instr :=
  emitStack code n ++ [.get r]

def locals (count : Nat) : Data := [1] ++ uint count ++ [0x7f]

def body (types : List Ty) (code : List Inst) (r : Nat) : Data :=
  locals code.length ++ (prologue types 0 ++
    ((instructions code types.length r).flatMap encode ++ [0x0b]))

def sizePrefix (xs : Data) := uint xs.length ++ xs
def segment (id : Nat) (xs : Data) := id :: sizePrefix xs
def header : Data := [0, 0x61, 0x73, 0x6d, 1, 0, 0, 0]

def signature (n : Nat) : Data :=
  [1, 0x60] ++ uint n ++ List.replicate n 0x7f ++ [1, 0x7f]

def exportData (label : Data) := 1 :: (sizePrefix label ++ [0,0])
def functions : Data := [1,0]
def codeData (fn : Data) := 1 :: sizePrefix fn

/-- Exact module on the call-free checked domain. Only the external
    label and parameter types precede the block and its result id. -/
def moduleBytes (label : List Nat) (types : List Ty) (code : List Inst) (r : Nat) : List Nat :=
  header ++ (segment 1 (signature types.length) ++ (segment 3 functions ++
    (segment 7 (exportData label) ++ segment 10 (codeData (body types code r)))))

/-! Prefix decoding. Each inverse theorem leaves all following bytes intact. -/

def readU : Data → Option (Nat × Data)
  | [] => none
  | b :: rest =>
    if b < 128 then some (b,rest)
    else (readU rest).map fun p => (b - 128 + 128 * p.1,p.2)

def extend (b : Nat) : Int :=
  if b ≥ 64 then (b : Int) - 128 else b

def readS : Data → Option (Int × Data)
  | [] => none
  | b :: rest =>
    if b < 128 then some (extend b,rest)
    else (readS rest).map fun p => ((b : Int) - 128 + 128 * p.1,p.2)

def ufinal : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => ufinal k (n / 128)

def sfinal : Nat → Int → Int
  | 0, n => n
  | k+1, n => sfinal k (n / 128)

theorem ucode_inverse (fuel n : Nat) (tail : Data) (fits : ufinal fuel n < 128) :
    readU (ucode fuel n ++ tail) = some (n,tail) := by
  induction fuel generalizing n with
  | zero =>
    change n < 128 at fits
    simp [ucode, readU, Nat.mod_eq_of_lt fits, fits]
  | succ k ih =>
    rw [ucode]
    split
    · rename_i stop
      simp [readU, stop]
    · rw [List.cons_append, readU, ite_eq_right (by omega), ih _ fits, Option.map_some]
      congr 2
      omega

theorem extend_last (n : Int) (h : Wasm.signedDone n) : extend (n % 128).toNat = n := by
  have x := Wasm.slast n h
  unfold extend
  split <;> split at x <;> omega

theorem scode_inverse (fuel : Nat) (n : Int) (tail : Data)
    (fits : Wasm.signedDone (sfinal fuel n)) :
    readS (scode fuel n ++ tail) = some (n,tail) := by
  induction fuel generalizing n with
  | zero =>
    change Wasm.signedDone n at fits
    have digit : (n % 128).toNat < 128 := by omega
    simp [scode,readS,digit,extend_last n fits]
  | succ k ih =>
    rw [scode]
    split
    · rename_i stop
      have digit : (n % 128).toNat < 128 := by omega
      simp [readS,digit,extend_last n stop]
    · rw [List.cons_append, readS, ite_eq_right (by omega), ih _ fits, Option.map_some]
      have h := Wasm.cont n
      congr 2
      omega

theorem uint_inverse (n : Nat) (tail : Data) (fits : n < 2^32) :
    readU (uint n ++ tail) = some (n,tail) :=
  ucode_inverse 4 n tail (Wasm.ufits n fits)

theorem sint_inverse (w : W) (tail : Data) :
    readS (sint w ++ tail) = some (w.toInt,tail) :=
  scode_inverse 4 w.toInt tail (Wasm.sfits _ (BitVec.le_toInt w) BitVec.toInt_lt)

def decode : Data → Option (Instr × Data)
  | [] => none
  | 0x41 :: tail => (readS tail).map fun p => (.const (BitVec.ofInt 32 p.1), p.2)
  | 0x20 :: tail => (readU tail).map fun p => (.get p.1,p.2)
  | 0x21 :: tail => (readU tail).map fun p => (.set p.1,p.2)
  | 0x1b :: tail => some (.select,tail)
  | b :: tail => (Wasm.operation b).map fun op => (.alu op,tail)

def encodable : Instr → Prop
  | .get i | .set i => i < 2^32
  | _ => True

theorem instruction_inverse (x : Instr) (tail : Data) (small : encodable x) :
    decode (encode x ++ tail) = some (x,tail) := by
  cases x with
  | const w => simp [encode, decode, sint_inverse]
  | get i | set i =>
    change i < 2^32 at small
    simp [encode,decode,uint_inverse _ _ small]
  | select => rfl
  | alu op => cases op <;> rfl

def decodeMany : Nat → Data → Option (List Instr × Data)
  | 0, bs => some ([],bs)
  | k+1, bs => do
    let (i,rest) ← decode bs
    let (is,tail) ← decodeMany k rest
    return (i::is,tail)

theorem sequence_inverse (xs : List Instr) (tail : Data)
    (small : ∀ x ∈ xs, encodable x) :
    decodeMany xs.length (xs.flatMap encode ++ tail) = some (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.flatMap_cons, List.append_assoc, decodeMany,
      instruction_inverse x _ (small x (by simp))]
    simp [ih (fun y hy => small y (by simp [hy]))]

/-! Every length used by the framing decoder is a WebAssembly u32. -/

theorem ulen (k v : Nat) : (ucode k v).length ≤ k+1 := by
  induction k generalizing v with
  | zero => simp [ucode]
  | succ k ih =>
    rw [ucode]
    split
    · simp
    · rw [List.length_cons]
      exact Nat.succ_le_succ (ih _)

theorem slen (k : Nat) (v : Int) : (scode k v).length ≤ k+1 := by
  induction k generalizing v with
  | zero => simp [scode]
  | succ k ih =>
    rw [scode]
    split
    · simp
    · rw [List.length_cons]
      exact Nat.succ_le_succ (ih _)

theorem uint_length (n : Nat) : (uint n).length ≤ 5 := ulen 4 n

theorem instruction_length (x : Instr) : (encode x).length ≤ 6 := by
  cases x with
  | const w => exact Nat.succ_le_succ (slen 4 w.toInt)
  | get i | set i => exact Nat.succ_le_succ (uint_length i)
  | alu _ | select => simp [encode]

theorem sequence_length (xs : List Instr) : (xs.flatMap encode).length ≤ 6 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := instruction_length x
    omega

theorem emitted_length (code : List Inst) (n : Nat) :
    (emitStack code n).length ≤ 5 * code.length := by
  induction code generalizing n with
  | nil => simp [emitStack]
  | cons i rest ih =>
    have count : (stackCode i).length ≤ 4 := by cases i <;> simp [stackCode]
    rw [emitStack, List.length_append, List.length_cons, List.length_cons]
    have := ih (n+1)
    omega

theorem prologue_length (ts : List Ty) (n : Nat) : (prologue ts n).length ≤ 13 * ts.length := by
  induction ts generalizing n with
  | nil => simp [prologue]
  | cons t ts ih =>
    have := ih (n+1)
    have len : (encode (.get n)).length ≤ 6 := instruction_length _
    cases t <;> simp only [prologue, guardBytes, List.length_append, List.length_cons,
      List.length_nil] <;> omega

theorem fn_length (types : List Ty) (code : List Inst) (r : Nat)
    (params : types.length ≤ 1000) (slots : types.length + code.length ≤ 50000) :
    (body types code r).length ≤ 1513014 := by
  have seq := sequence_length (instructions code types.length r)
  have lower := emitted_length code types.length
  have pro := prologue_length types 0
  have dec := uint_length code.length
  simp only [instructions,List.length_append,List.length_cons,List.length_nil] at seq
  simp only [body,locals,instructions,List.length_append,List.length_cons,List.length_nil]
  omega

def consume (expected xs : Data) : Option Data :=
  if xs.take expected.length = expected then some (xs.drop expected.length) else none

theorem consume_prefix (xs tail : Data) : consume xs (xs ++ tail) = some tail := by
  simp [consume]

def readSize (xs : Data) : Option (Data × Data) := do
  let (n,rest) ← readU xs
  if n ≤ rest.length then some (rest.take n,rest.drop n) else none

theorem size_inverse (xs tail : Data) (fits : xs.length < 2^32) :
    readSize (sizePrefix xs ++ tail) = some (xs,tail) := by
  rw [readSize, sizePrefix, List.append_assoc, uint_inverse _ _ fits]
  simp

def readSegment (id : Nat) (xs : Data) : Option (Data × Data) := do
  let rest ← consume [id] xs
  readSize rest

theorem segment_inverse (id : Nat) (xs tail : Data) (fits : xs.length < 2^32) :
    readSegment id (segment id xs ++ tail) = some (xs,tail) := by
  change readSegment id ([id] ++ (sizePrefix xs ++ tail)) = _
  rw [readSegment, consume_prefix]
  exact size_inverse xs tail fits

def member (tag : Nat) (xs trailer : Data) : Option Data := do
  let rest ← consume [tag] xs
  let (value,last) ← readSize rest
  if last = trailer then some value else none

theorem member_inverse (tag : Nat) (xs trailer : Data) (fits : xs.length < 2^32) :
    member tag ([tag] ++ (sizePrefix xs ++ trailer)) trailer = some xs := by
  rw [member,consume_prefix]
  simp [size_inverse _ _ fits]

def unpack (arity : Nat) (input : Data) : Option (Data × Data) := do
  let start ← consume header input
  let (sig,rest) ← readSegment 1 start
  let (fs,rest) ← readSegment 3 rest
  let (exports,rest) ← readSegment 7 rest
  let (contents,rest) ← readSegment 10 rest
  if sig = signature arity ∧ fs = functions ∧ rest = [] then
    let label ← member 1 exports [0,0]
    let payload ← member 1 contents []
    return (label,payload)
  else none

theorem module_inverse (label : Data) (ts : List Ty) (xs : List Inst) (r : Nat)
    (name : label.length ≤ 255) (params : ts.length ≤ 1000)
    (slots : ts.length + xs.length ≤ 50000) :
    unpack ts.length (moduleBytes label ts xs r) = some (label,body ts xs r) := by
  have sigFit : (signature ts.length).length < 2^32 := by
    have := uint_length ts.length
    simp only [signature,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  have expFit : (exportData label).length < 2^32 := by
    have := uint_length label.length
    simp only [exportData,sizePrefix,List.length_cons,List.length_append,List.length_nil]
    omega
  have fnFit := fn_length ts xs r params slots
  have codeFit : (codeData (body ts xs r)).length < 2^32 := by
    have := uint_length (body ts xs r).length
    rw [codeData, List.length_cons, sizePrefix, List.length_append]
    omega
  have last := segment_inverse 10 _ [] codeFit
  rw [List.append_nil] at last
  have named := member_inverse 1 label [0,0] (by omega)
  have payload := member_inverse 1 (body ts xs r) [] (by omega)
  rw [List.append_nil] at payload
  change member 1 (exportData label) [0,0] = _ at named
  change member 1 (codeData (body ts xs r)) [] = _ at payload
  simp only [moduleBytes, unpack, consume_prefix, Option.bind_some, Option.bind_eq_bind,
    segment_inverse _ _ _ sigFit, segment_inverse 3 functions _ (by decide),
    segment_inverse _ _ _ expFit, last, named, payload]
  simp

theorem signed_boundaries :
    sint 0xffffffff = [0x7f] ∧ sint 0xffffffbf = [0xbf,0x7f] ∧
    sint 0x80000000 = [0x80,0x80,0x80,0x80,0x78] ∧
    sint 0x7fffffff = [0xff,0xff,0xff,0xff,0x07] ∧
    uint 128 = [0x80,1] ∧ uint 0xffffffff = [0xff,0xff,0xff,0xff,15] := by decide

theorem negative_module :
    moduleBytes [120] [] [.word 0xffffffff] 0 =
      [0,97,115,109,1,0,0,0, 1,5,1,96,0,1,127, 3,2,1,0, 7,5,1,1,120,0,0,
       10,12,1,10,1,1,127,65,127,33,0,32,0,11] := by rfl

theorem guarded_module :
    moduleBytes [103,95,50] [.word,.bit]
      [.word 0xffffffbf,.boolean true,.select 1 2 0] 4 =
      [0,97,115,109,1,0,0,0, 1,7,1,96,2,127,127,1,127, 3,2,1,0, 7,7,1,3,103,95,50,0,0,
       10,35,1,33,1,3,127, 32,1,65,1,75,4,64,0,11, 65,191,127,33,2, 65,1,33,3,
       32,2,32,0,32,1,27,33,4, 32,4,11] := by rfl

/-! Recover local-index bounds from the scalar type checker. -/

def context (types : List Ty) : Ctx := fun i => types[i]?
def noImports : Signatures := fun _ => none
def noCalls : Calls := fun _ _ => 0

theorem closed : Realizes noImports noCalls := by
  intro _ _ _ _ h
  contradiction

def Below (Γ : Ctx) (n : Nat) : Prop := ∀ i t, Γ i = some t → i < n

theorem arguments (ts : List Ty) : Below (context ts) ts.length := by
  intro i t h
  unfold context at h
  apply Classical.byContradiction
  intro bad
  rw [List.getElem?_eq_none (by omega)] at h
  contradiction

theorem additional {Γ : Ctx} {n : Nat} (bound : Below Γ n) (u : Ty) :
    Below (put Γ n (some u)) (n+1) := by
  intro j t h
  by_cases eq : j = n
  · omega
  · have old : Γ j = some t := by simpa [put,eq] using h
    exact Nat.lt_succ_of_lt (bound _ _ old)

theorem uses_bound (i : Inst) {Γ : Ctx} {n : Nat} {u : Ty}
    (bound : Below Γ n) (size : n < 2^32) (ok : infer noImports Γ i = some u) :
    localInst i = true ∧ ∀ x ∈ stackCode i, encodable x := by
  cases i with
  | word _ | boolean _ => simp [localInst,stackCode,encodable]
  | call => simp [infer,noImports] at ok
  | select c a b =>
    simp only [infer] at ok
    split at ok
    · rename_i h
      have guard := Nat.lt_trans (bound c _ h.1) size
      have yes := Nat.lt_trans (bound a _ ok) size
      have no := Nat.lt_trans (bound b _ (h.2.symm.trans ok)) size
      simp [localInst,stackCode,encodable,guard,yes,no]
    · contradiction
  | binary op a b =>
    cases h : Γ a with
    | none => simp [infer,h] at ok
    | some t =>
      have hb : Γ b = some t := by
        apply Classical.byContradiction
        intro bad
        simp [infer,h,bad] at ok
      have lhs := Nat.lt_trans (bound a _ h) size
      have rhs := Nat.lt_trans (bound b _ hb) size
      simp [localInst,stackCode,encodable,lhs,rhs]

theorem checked_bounds (code : List Inst) {Γ Δ : Ctx} {n : Nat}
    (bound : Below Γ n) (size : n + code.length ≤ 50000)
    (ok : check noImports code n Γ = some Δ) :
    code.all localInst ∧ Below Δ (n+code.length) ∧
      ∀ x ∈ emitStack code n, encodable x := by
  induction code generalizing n Γ with
  | nil =>
    simp [check] at ok
    subst Δ
    simp [emitStack,bound]
  | cons i code ih =>
    cases h : infer noImports Γ i with
    | none => simp [check,h] at ok
    | some t =>
      rw [List.length_cons] at size
      have small : n < 2^32 := by omega
      obtain ⟨loc, uses⟩ := uses_bound i bound small h
      obtain ⟨calls,fresh,tail⟩ := ih (additional bound t) (by omega) (by simpa [check,h] using ok)
      refine ⟨by simp [loc,calls],?_,?_⟩
      · rw [List.length_cons,show n + (code.length+1) = n+1 + code.length by omega]
        exact fresh
      · intro x hx
        rw [emitStack,List.mem_append,List.mem_cons] at hx
        rcases hx with member | rfl | member
        · exact uses x member
        · exact small
        · exact tail x member

/-! The Boolean entry guard executes three instructions followed by
    a void conditional whose only branch traps. -/

def guardTest (i : Nat) : List Instr := [.get i, .const 1, .alu .gt]
def trapIf : Data := [0x04, 0x40, 0, 0x0b]

theorem guard_inverse (i : Nat) (tail : Data) (fits : i < 2^32) :
    decodeMany 3 (guardBytes i ++ tail) = some (guardTest i,trapIf ++ tail) := by
  have same : guardBytes i = (guardTest i).flatMap encode ++ trapIf := by
    simp only [guardBytes,guardTest,List.flatMap_cons,List.flatMap_nil,List.append_assoc]
    rfl
  rw [same,List.append_assoc]
  exact sequence_inverse (guardTest i) (trapIf ++ tail) (by simp [guardTest,encodable]; exact fits)

def admitted (ρ : Env) : List Ty → Nat → Bool
  | [], _ => true
  | .word :: ts, i => admitted ρ ts (i+1)
  | .bit :: ts, i => decide (ρ i = 0 ∨ ρ i = 1) && admitted ρ ts (i+1)

theorem admitted_iff (ρ : Env) (ts : List Ty) (i : Nat) :
    admitted ρ ts i ↔ ∀ j t, ts[j]? = some t → Well t (ρ (i+j)) := by
  induction ts generalizing i with
  | nil => simp [admitted]
  | cons t ts ih =>
    have step : admitted ρ (t :: ts) i ↔ Well t (ρ i) ∧ admitted ρ ts (i+1) := by
      cases t <;> simp [admitted,Well]
    rw [step,ih]
    constructor
    · rintro ⟨hd,rest⟩ j u h
      cases j with
      | zero =>
        simp at h
        subst u
        exact hd
      | succ j =>
        rw [show i + j.succ = i + 1 + j by omega]
        exact rest j u h
    · intro h
      refine ⟨h 0 t rfl,?_⟩
      intro j u hu
      rw [show i + 1 + j = i + j.succ by omega]
      exact h (j+1) u hu

theorem input_model (ρ : Env) (ts : List Ty) :
    admitted ρ ts 0 ↔ Models (context ts) ρ := by
  simp only [admitted_iff, Nat.zero_add, Models, context]

def guardRun (ρ : Env) : List Ty → Nat → Data → Option Data
  | [], _, bs => some bs
  | .word :: ts, i, bs => guardRun ρ ts (i+1) bs
  | .bit :: ts, i, bs => do
    let (test,tail) ← decodeMany 3 bs
    let rest ← consume trapIf tail
    let (_,condition) ← stackRun test ρ []
    if condition = [0] then guardRun ρ ts (i+1) rest else none

theorem guard_result (i : Nat) (ρ : Env) :
    stackRun (guardTest i) ρ [] =
      some (ρ, [if ρ i = 0 ∨ ρ i = 1 then 0 else 1]) := by
  change some (ρ,[Op.gt.eval (ρ i) 1]) = _
  by_cases h : ρ i = 0 ∨ ρ i = 1
  · rcases h with h | h <;> rw [h] <;> rfl
  · have gt : ρ i > 1 := by
      rw [GT.gt,BitVec.lt_def]
      simp only [← BitVec.toNat_inj] at h
      change ¬((ρ i).toNat = 0 ∨ (ρ i).toNat = 1) at h
      change 1 < (ρ i).toNat
      omega
    rw [ite_eq_right h, Op.eval,bit,ite_eq_left (decide_eq_true gt)]

theorem guard_correct (ts : List Ty) (ρ : Env) (i : Nat) (tail : Data)
    (size : i + ts.length ≤ 1000) :
    guardRun ρ ts i (prologue ts i ++ tail) = if admitted ρ ts i then some tail else none := by
  induction ts generalizing i with
  | nil => rfl
  | cons t ts ih =>
    rw [List.length_cons] at size
    have rest := ih (i+1) (by omega)
    cases t with
    | word => exact rest
    | bit =>
      rw [prologue,List.append_assoc,guardRun,guard_inverse _ _ (by omega)]
      simp only [Option.bind_eq_bind,Option.bind_some,consume_prefix,guard_result,admitted]
      by_cases ok : ρ i = 0 ∨ ρ i = 1
      · simp only [ite_eq_left ok,decide_eq_true ok,Bool.true_and]
        exact rest
      · simp only [ite_eq_right ok,decide_eq_false ok,Bool.false_and]
        rfl

/-! Execute the recovered instruction bytes. The decoder needs only the
    type list for guard placement and the counts from a checked block. -/

theorem stack_append (xs ys : List Instr) (ρ : Env) (s : Stack) :
    stackRun (xs ++ ys) ρ s =
      (stackRun xs ρ s).bind (fun p => stackRun ys p.1 p.2) := by
  induction xs generalizing ρ s with
  | nil => rfl
  | cons x xs ih =>
    cases eq : step ρ s x with
    | none => simp [stackRun,eq]
    | some p => simp [stackRun,eq,ih]

def runBody (types : List Ty) (count steps : Nat) (ρ : Env) (bs : Data) : Option W := do
  let instructionsAndGuards ← consume (locals count) bs
  let raw ← guardRun ρ types 0 instructionsAndGuards
  let (xs,tail) ← decodeMany steps raw
  if tail = [0x0b] then
    let (_,stack) ← stackRun xs ρ []
    match stack with
    | [result] => some result
    | _ => none
  else none

def runModule (label : Data) (types : List Ty) (count steps : Nat) (ρ : Env)
    (bs : Data) : Option W := do
  let (exported,payload) ← unpack types.length bs
  if exported = label then runBody types count steps ρ payload else none

theorem typed_stack (types : List Ty) (code : List Inst) (r : Nat) (ρ : Env)
    {Δ : Ctx} (params : types.length ≤ 1000) (slots : types.length + code.length ≤ 50000)
    (ok : check noImports code types.length (context types) = some Δ)
    {out : Ty} (result : Δ r = some out) (m : Models (context types) ρ) :
    runBody types code.length (instructions code types.length r).length ρ (body types code r) =
      some (execute noCalls code types.length ρ r) := by
  obtain ⟨cf,fresh,small⟩ := checked_bounds code (arguments types) slots ok
  have fits : ∀ x ∈ instructions code types.length r, encodable x := by
    intro x hx
    rw [instructions,List.mem_append,List.mem_singleton] at hx
    rcases hx with old | rfl
    · exact small x old
    · change r < 2^32
      have := fresh r _ result
      omega
  have accept := (input_model ρ types).mpr m
  have executeStack := stack_correct code [] cf closed m ok
  rw [runBody,body,consume_prefix]
  simp only [Option.bind_eq_bind,Option.bind_some,guard_correct types ρ 0 _ (by simpa using params),
    accept,ite_true,sequence_inverse (instructions code types.length r) _ fits]
  rw [instructions,stack_append,executeStack]
  rfl

theorem module_result (label : Data) (types : List Ty) (code : List Inst) (r : Nat) (ρ : Env)
    {Δ : Ctx} {out : Ty} (name : label.length ≤ 255) (params : types.length ≤ 1000)
    (slots : types.length + code.length ≤ 50000)
    (ok : check noImports code types.length (context types) = some Δ)
    (result : Δ r = some out) :
    runModule label types code.length (instructions code types.length r).length ρ
      (moduleBytes label types code r) =
      if admitted ρ types 0 then some (execute noCalls code types.length ρ r) else none := by
  rw [runModule,module_inverse _ _ _ _ name params slots]
  simp only [Option.bind_eq_bind,Option.bind_some,ite_true]
  cases valid : admitted ρ types 0 with
  | true => exact typed_stack types code r ρ params slots ok result ((input_model ρ types).mp valid)
  | false =>
    rw [runBody,body,consume_prefix]
    simp only [Option.bind_eq_bind,Option.bind_some,guard_correct types ρ 0 _ (by simpa using params),
      valid]
    rfl

theorem concrete_result (bytes label : Data) (types : List Ty) (code : List Inst)
    (r : Nat) (ρ : Env) {Δ : Ctx} {out : Ty}
    (matchesBytes : bytes = moduleBytes label types code r)
    (name : label.length ≤ 255) (params : types.length ≤ 1000)
    (slots : types.length + code.length ≤ 50000)
    (ok : check noImports code types.length (context types) = some Δ)
    (result : Δ r = some out) (m : Models (context types) ρ) :
    runModule label types code.length (instructions code types.length r).length ρ bytes =
      some (execute noCalls code types.length ρ r) ∧
    Well out (execute noCalls code types.length ρ r) := by
  rw [matchesBytes,module_result label types code r ρ name params slots ok result,
    ite_eq_left ((input_model _ _).mpr m)]
  exact ⟨rfl,valid_output closed _ m ok result⟩

#print axioms uint_inverse
#print axioms sint_inverse
#print axioms instruction_inverse
#print axioms sequence_inverse
#print axioms module_inverse
#print axioms input_model
#print axioms guard_correct
#print axioms module_result
#print axioms concrete_result
#print axioms signed_boundaries
#print axioms negative_module
#print axioms guarded_module

/-! All components denote octets. This relies only on the supplied name
    being byte-valued. The host separately checks the identifier grammar. -/

def Octets (xs : Data) : Prop := ∀ b ∈ xs, b < 256

theorem cons_octets (a : Nat) (xs : Data) :
    Octets (a :: xs) ↔ a < 256 ∧ Octets xs := by simp [Octets]

theorem append_octets (xs ys : Data) :
    Octets (xs ++ ys) ↔ Octets xs ∧ Octets ys := by
  simp only [Octets,List.forall_mem_append]

theorem uint_octets (v : Nat) : Octets (uint v) := by
  suffices ∀ k n : Nat, Octets (ucode k n) from this 4 v
  intro k
  induction k with
  | zero => intro n; simp [ucode,Octets]; omega
  | succ k ih =>
    intro n
    rw [ucode]
    split
    · simp [Octets]; omega
    · rw [cons_octets]
      exact ⟨by omega,ih _⟩

theorem sint_octets (v : W) : Octets (sint v) := by
  suffices ∀ k : Nat, ∀ n : Int, Octets (scode k n) from this 4 v.toInt
  intro k
  induction k with
  | zero => intro n; simp [scode,Octets]; omega
  | succ k ih =>
    intro n
    rw [scode]
    split
    · simp [Octets]; omega
    · rw [cons_octets]
      exact ⟨by omega,ih _⟩

theorem no_octets : Octets [] := by simp [Octets]

theorem encoded_octets (i : Instr) : Octets (encode i) := by
  cases i with
  | alu op => cases op <;> simp [encode,Wasm.opcode,Octets]
  | const _ => simp [encode,cons_octets,sint_octets]
  | get _ | set _ => simp [encode,cons_octets,uint_octets]
  | select => simp [encode,Octets]

theorem guard_octets (ts : List Ty) (n : Nat) : Octets (prologue ts n) := by
  induction ts generalizing n with
  | nil => exact no_octets
  | cons t ts ih =>
    cases t with
    | word => exact ih _
    | bit =>
      rw [prologue,append_octets,guardBytes,append_octets]
      exact ⟨⟨encoded_octets _,by simp [Octets,Wasm.opcode]⟩,ih _⟩

theorem prefix_octets (xs : Data) (ok : Octets xs) : Octets (sizePrefix xs) := by
  rw [sizePrefix, append_octets]
  exact ⟨uint_octets _,ok⟩

theorem segment_octets (id : Nat) (xs : Data) (tag : id < 256) (ok : Octets xs) :
    Octets (segment id xs) := by
  rw [segment, cons_octets]
  exact ⟨tag, prefix_octets xs ok⟩

theorem module_octets (label : Data) (types : List Ty) (code : List Inst) (r : Nat)
    (bytes : Octets label) : Octets (moduleBytes label types code r) := by
  have scalar : Octets (List.replicate types.length 127) := by
    intro b h
    have eq := (List.mem_replicate.mp h).2
    omega
  have seq (xs : List Instr) : Octets (xs.flatMap encode) := by
    induction xs with
    | nil => exact no_octets
    | cons x xs ih =>
      rw [List.flatMap_cons,append_octets]
      exact ⟨encoded_octets x,ih⟩
  have sigok : Octets (signature types.length) := by
    simp [signature,append_octets,cons_octets,no_octets,uint_octets,scalar]
  have expok : Octets (exportData label) := by
    simp [exportData,append_octets,cons_octets,no_octets,prefix_octets label bytes]
  have payload : Octets (body types code r) := by
    simp [body,locals,append_octets,cons_octets,no_octets,guard_octets,seq,uint_octets]
  have co : Octets (codeData (body types code r)) := by
    rw [codeData,cons_octets]
    exact ⟨by decide,prefix_octets _ payload⟩
  simp only [moduleBytes,append_octets]
  exact ⟨by simp [header,Octets], segment_octets _ _ (by decide) sigok,
    segment_octets 3 functions (by decide) (by simp [functions,Octets]),
    segment_octets _ _ (by decide) expok,segment_octets _ _ (by decide) co⟩

#print axioms module_octets
end Sator.WasmBytes
