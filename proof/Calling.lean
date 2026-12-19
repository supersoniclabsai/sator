import Native

/-! Executing the scalar x86-64 object wrapper. Addresses in the stack
    environment are byte offsets relative to the allocated frame. The
    interface to the caller is a 32-bit word in each argument location. -/
namespace Sator.Calling
open Core Leaf

abbrev Code := List Nat

structure Frame where
  regs : Env
  mem : Env

def save (f : Frame) (i : Nat) (v : W) : Frame :=
  ⟨put f.regs 0 v, put f.mem (4*i) v⟩

def loadReg (f : Frame) (ext m : Nat) (bs : Code) : Option (W × Code) :=
  if 0xc0 ≤ m ∧ m < 0xc8 then some (f.regs (ext + m%8), bs) else none

def fetch (f : Frame) : Code → Option (W × Code)
  | 0x41 :: 0x8b :: m :: bs => loadReg f 8 m bs
  | 0x8b :: 0x84 :: 0x24 :: a :: b :: c :: d :: bs =>
    let offset := X86.read [a,b,c,d]
    if offset < 2^31 then some (f.mem offset, bs) else none
  | 0x8b :: m :: bs => loadReg f 0 m bs
  | _ => none

def convert (t : Ty) (x : W) (bytes : Code) : Option (W × Code) :=
  match t, bytes with
  | .word, bs => some (x, bs)
  | .bit, 0x85::0xc0::0x0f::0x95::0xc0::0x0f::0xb6::0xc0::bs => some (bit (x != 0), bs)
  | _, _ => none

def copy (t : Ty) (f : Frame) (bs : Code) : Option (Frame × Code) := do
  let (v,tail) ← fetch f bs
  let (x,tail) ← convert t v tail
  let (.store i,rest) ← X86.decode tail | none
  return (save f i x,rest)

def param (abi : Abi) (slots i : Nat) (f : Frame) (t : Ty) :=
  Interop.normalize t (incoming abi slots f.regs f.mem i)

def move (abi : Abi) (slots i : Nat) (f : Frame) (t : Ty) :=
  save f i (param abi slots i f t)

theorem register_load {abi : Abi} {r : Nat} (h : r ∈ registers abi) (f : Frame) (tail : Code) :
    fetch f ((if r ≥ 8 then [0x41] else []) ++ [0x8b, 0xc0 + r%8] ++ tail) =
    some (f.regs r,tail) := by
  cases abi <;> simp [registers] at h
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem stack_load (f : Frame) (offset : Nat) (h : offset < 2^31) (tail : Code) :
    fetch f ([0x8b,0x84,0x24] ++ X86.le offset ++ tail) = some (f.mem offset, tail) := by
  change (if X86.read (X86.le offset) < 2^31 then some (f.mem (X86.read (X86.le offset)),tail)
          else none) = _
  have le : X86.read (X86.le offset) = offset := by
    simpa using X86.read_le offset [] (by omega)
  simp [le, h]

theorem boolean (v : W) : bit (v != 0) = Interop.normalize .bit v := by
  by_cases zero : v = 0 <;> simp [bit, zero, Interop.normalize]

def norm : Ty → Code
  | .word => []
  | .bit => [0x85,0xc0,0x0f,0x95,0xc0,0x0f,0xb6,0xc0]

theorem conversion (t : Ty) (v : W) (tail : Code) :
    convert t v (norm t ++ tail) = some (Interop.normalize t v, tail) := by
  cases t with
  | word => rfl
  | bit => simp only [norm,convert,List.cons_append,List.nil_append,boolean]

theorem copy_ok (abi : Abi) (slots i : Nat) (f : Frame) (t : Ty) (tail : Code)
    (cap : slots ≤ 1008) (live : i < slots) :
    copy t f (Containers.copyIn abi slots i t ++ tail) = some (move abi slots i f t, tail) := by
  have store := X86.invert (.store i) tail (by change 4*i < 2^31; omega)
  let input := match (registers abi)[i]? with
    | some r => (if r ≥ 8 then [0x41] else []) ++ [0x8b,0xc0+r%8]
    | none => [0x8b,0x84,0x24] ++ X86.le (stackOffset abi slots i)
  have gets (rest : Code) : fetch f (input ++ rest) =
      some (incoming abi slots f.regs f.mem i,rest) := by
    unfold input incoming
    cases h : (registers abi)[i]? with
    | some r => exact register_load (List.mem_of_getElem? h) f rest
    | none =>
      have bound := input_bound abi cap live
      exact stack_load f (stackOffset abi slots i) (by omega) rest
  have layout : Containers.copyIn abi slots i t =
      input ++ norm t ++ X86.encode (.store i) := by cases t <;> rfl
  rw [layout,List.append_assoc,List.append_assoc]
  simp [copy, gets, conversion, store, move, param]

/-- The destination cannot alias an unconsumed argument, even when it
    lies in the caller's stack area instead of an incoming register. -/
theorem untouched (abi : Abi) (slots i j : Nat) (f : Frame) (v : W)
    (cap : slots ≤ 1008) (live : i < slots) :
    incoming abi slots (save f i v).regs (save f i v).mem j =
    incoming abi slots f.regs f.mem j := by
  unfold incoming
  cases h : (registers abi)[j]? with
  | some r =>
    have ne : r ≠ 0 := by
      intro e
      subst r
      exact (Leaf.untouched abi).2.1 (List.mem_of_getElem? h)
    simp [save,put,ne]
  | none =>
    have ne : stackOffset abi slots j ≠ 4*i := by
      have := outside abi slots j i cap live
      omega
    simp [save,put,ne]

def install (abi : Abi) (slots : Nat) : List Ty → Nat → Frame → Frame
  | [], _, f => f
  | t::ts, i, f => install abi slots ts (i+1) (move abi slots i f t)

def copies : List Ty → Frame → Code → Option (Frame × Code)
  | [], f, bs => some (f,bs)
  | t::ts, f, bs => do
    let (f,bs) ← copy t f bs
    copies ts f bs

def moves (abi : Abi) (slots start : Nat) (ts : List Ty) : Code :=
  (ts.zipIdx start).flatMap fun (t,i) => Containers.copyIn abi slots i t

theorem copies_ok (abi : Abi) (slots i : Nat) (f : Frame) (ts : List Ty) (tail : Code)
    (cap : slots ≤ 1008) (space : i + ts.length ≤ slots) :
    copies ts f (moves abi slots i ts ++ tail) = some (install abi slots ts i f, tail) := by
  induction ts generalizing i f with
  | nil => rfl
  | cons t ts ih =>
    rw [List.length_cons] at space
    have layout : moves abi slots i (t::ts) =
        Containers.copyIn abi slots i t ++ moves abi slots (i+1) ts := by
      simp [moves,List.zipIdx_cons]
    rw [layout,List.append_assoc,copies,copy_ok _ _ _ _ _ _ cap (by omega)]
    exact ih _ _ (by omega)

theorem earlier (abi : Abi) (slots i j : Nat) (f : Frame) (ts : List Ty) (h : j < i) :
    (install abi slots ts i f).mem (4*j) = f.mem (4*j) := by
  induction ts generalizing i f with
  | nil => rfl
  | cons t ts ih =>
    have ne : 4*j ≠ 4*i := by omega
    rw [install,ih _ _ (by omega)]
    simp [move,save,put,ne]

theorem parameter (abi : Abi) (slots i k : Nat) (f : Frame) (ts : List Ty) (t : Ty)
    (cap : slots ≤ 1008) (space : i + ts.length ≤ slots) (atK : ts[k]? = some t) :
    (install abi slots ts i f).mem (4*(i+k)) = param abi slots (i+k) f t := by
  induction ts generalizing i k f with
  | nil => simp at atK
  | cons ty ts ih =>
    rw [List.length_cons] at space
    cases k with
    | zero =>
      simp at atK
      subst ty
      rw [Nat.add_zero,install,earlier _ _ _ _ _ _ (by omega)]
      simp [move,save,put]
    | succ k =>
      rw [show i + k.succ = i + 1 + k by omega, install, ih _ _ _ (by omega) atK]
      unfold param move
      rw [untouched _ _ _ _ _ _ cap (by omega)]

def words (f : Frame) : Env := fun i => f.mem (4*i)

theorem agree (abi : Abi) (slots : Nat) (f : Frame) (ts : List Ty)
    (cap : slots ≤ 1008) (space : ts.length ≤ slots) :
    CAbiBytes.Agree (CAbi.context ts) (words (install abi slots ts 0 f))
      (placed abi slots f.regs f.mem ts) := by
  intro i t h
  unfold CAbi.context at h
  rw [placed,h]
  simpa [words,param] using parameter abi slots 0 i f ts t cap (by omega) h

def subRsp : Code → Option (Nat × Code)
  | 0x48::0x81::0xec::a::b::c::d::tail =>
    let n := X86.read [a,b,c,d]
    if n < 2^31 then some (n,tail) else none
  | _ => none

def addRspRet : Code → Option (Nat × Code)
  | 0x48::0x81::0xc4::a::b::c::d::0xc3::tail =>
    let n := X86.read [a,b,c,d]
    if n < 2^31 then some (n,tail) else none
  | _ => none

theorem delta {n : Nat} (h : n < 4096) : X86.read (X86.le n) = n ∧ n < 2^31 :=
  ⟨by simpa using X86.read_le n [] (by omega), by omega⟩

theorem sub_ok (abi : Abi) (slots : Nat) (ts : List Ty) (tail : Code) (cap : slots ≤ 1008) :
    subRsp (Containers.start abi ts slots ++ tail) =
      some (reservation abi slots, moves abi slots 0 ts ++ tail) := by
  let n := reservation abi slots
  have d := delta (space abi slots cap).2.1
  change (if X86.read (X86.le n) < 2^31
          then some (X86.read (X86.le n), moves abi slots 0 ts ++ tail) else none) = _
  simp [n,d.1,d.2]

theorem add_ok (abi : Abi) (slots : Nat) (tail : Code) (cap : slots ≤ 1008) :
    addRspRet (Containers.finish abi slots ++ tail) = some (reservation abi slots, tail) := by
  let n := reservation abi slots
  have d := delta (space abi slots cap).2.1
  change (if X86.read (X86.le n) < 2^31 then some (X86.read (X86.le n), tail) else none) = _
  simp [n,d.1,d.2]

def cpu (f : Frame) : Target.CPU := ⟨words f, f.regs 0, false⟩
def initial (f : Frame) : RegisterBytes.Initial := ⟨f.regs,none⟩

/-- The caller supplies addressable stack storage and a valid return
    address. The result records the stack pointer after RET consumes it. -/
def invoke (ts : List Ty) (b : Laws.Body) (plan : Native.Plan) (size sp : Nat)
    (f : Frame) (bs : Code) : Option (Bytes.Data × Nat × Code) := do
  let (allocation,bs) ← subRsp bs
  if allocation > sp then return ← none
  let (g,bs) ← copies ts f bs
  let (out,bs) ← Native.run plan b size (initial g) bs (cpu g)
  let (released,bs) ← addRspRet bs
  return (out,sp-allocation + released + 8,bs)

def Returns (abi : Abi) (ts : List Ty) (source target : Laws.Body)
    (plan : Native.Plan) (size : Nat) (text : Code) : Prop :=
  let slots := ts.length + target.code.length
  ∀ (sp : Nat) (f : Frame) (tail : Code), sp % 16 = 8 → reservation abi slots ≤ sp →
    (sp - reservation abi slots) % 16 = 0 ∧
    invoke ts target plan size sp f (text ++ tail) =
      some (Bytes.encode (Laws.result source (placed abi slots f.regs f.mem ts)),sp+8,tail)

theorem returns {abi : Abi} {ts : List Ty} {out : Ty} {source target : Laws.Body}
    {plan : Native.Plan} {raw text : Code} (valid : Certificate.Valid ts out source target)
    (code : Native.Certified plan target raw)
    (layout : Native.wrapped abi ts target raw = text) (cap : ts.length + target.code.length ≤ 1008) :
    Returns abi ts source target plan raw.length text := by
  subst text
  let slots := ts.length + target.code.length
  intro sp f tail aligned room
  have stack := Leaf.unwind abi room aligned cap
  refine ⟨stack.1, ?_⟩
  let g := install abi slots ts 0 f
  have enough : ts.length ≤ slots := by unfold slots; omega
  have same := agree abi slots f ts cap enough
  have model : Models (CAbi.context ts) (cpu g).mem := by
    intro i ty h
    change Well ty (words (install abi slots ts 0 f) i)
    rw [same i ty h]
    exact Leaf.typed abi slots f.regs f.mem ts i ty h
  have identity : Laws.result source (cpu g).mem =
      Laws.result source (placed abi slots f.regs f.mem ts) := by
    obtain ⟨n,Δ,ok,ret⟩ := Certificate.evidence valid.original
    rw [Laws.result,Laws.result,n]
    exact CAbiBytes.result_agrees same ok ret
  have body := Native.observed valid code (initial g) (Containers.finish abi slots ++ tail) (cpu g) model
  rw [identity] at body
  unfold Native.observe at body
  have cs := copies_ok abi slots 0 f ts (raw ++ (Containers.finish abi slots ++ tail))
    cap (by omega)
  have safe : ¬ reservation abi slots > sp := Nat.not_lt.mpr room
  unfold Native.wrapped Containers.text
  rw [List.append_assoc,List.append_assoc]
  dsimp only [g, slots] at body cs safe
  simp [invoke, sub_ok abi _ ts _ cap, safe, cs, body, add_ok abi _ _ cap,
    Nat.sub_add_cancel room]

#print axioms returns
#print axioms copy_ok
#print axioms copies_ok
#print axioms parameter
#print axioms agree
#print axioms untouched
end Sator.Calling
