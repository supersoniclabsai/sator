import WasmBytes

/-! Functional model of opera/wasm.sator. The host passes four-word MIR
    records, never target opcodes. The signed encoding loop operates on
    unsigned U32 bit patterns, including the sign extension at every step. -/
namespace Sator.OperaWasm
open Core Target WasmBytes

def next (n : W) : W :=
  (n >>> 7) + (if n.toNat ≥ 0x80000000 then 0xfe000000 else 0)

def digit (n : W) : Nat := (n &&& 127).toNat

def more (n : W) : Prop := 64 ≤ n.toNat ∧ n.toNat < 0xffffffc0

instance (n : W) : Decidable (more n) := by unfold more; infer_instance

private theorem next_nat (n : W) : (next n).toNat =
    n.toNat / 128 + (if n.toNat ≥ 2147483648 then 4261412864 else 0) := by
  have b := n.isLt
  unfold next
  split
  · rw [BitVec.toNat_add,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    change (n.toNat / 128 + 4261412864) % 4294967296 = n.toNat / 128 + 4261412864
    exact Nat.mod_eq_of_lt (by omega)
  · rw [BitVec.toNat_add,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    change (n.toNat / 128 + 0) % 4294967296 = n.toNat / 128 + 0
    exact Nat.mod_eq_of_lt (by omega)

theorem step_signed (n : W) :
    (next n).toInt = n.toInt / 128 ∧ digit n = (n.toInt % 128).toNat ∧
    (more n ↔ ¬Wasm.signedDone n.toInt) := by
  have b := n.isLt
  have d : digit n = n.toNat % 128 := by
    rw [digit, BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod n.toNat 7
  rw [d, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, next_nat]
  unfold more Wasm.signedDone
  generalize n.toNat = v at *
  by_cases large : v ≥ 2147483648
  · rw [ite_eq_left large,ite_eq_right (by omega),ite_eq_right (by omega)]
    omega
  · rw [ite_eq_right large,ite_eq_left (by omega),ite_eq_left (by omega)]
    omega

-- Exhausting the fuel is an explicit error. Four continuations and one
-- final byte suffice even at the extremes of the signed i32 range.
def signed : Nat → W → Option Data
  | 0, n => if more n then none else some [digit n]
  | k+1, n =>
    if more n then (signed k (next n)).map ((128 + digit n) :: ·)
    else some [digit n]

theorem signed_loop (k : Nat) (n : W) (fits : Wasm.signedDone (sfinal k n.toInt)) :
    signed k n = some (scode k n.toInt) := by
  induction k generalizing n with
  | zero =>
    obtain ⟨_,d,cont⟩ := step_signed n
    change Wasm.signedDone n.toInt at fits
    rw [signed, ite_eq_right (fun h => cont.mp h fits),scode,d]
  | succ k ih =>
    obtain ⟨step,d,cont⟩ := step_signed n
    unfold Wasm.signedDone at cont
    rw [signed,scode,d]
    by_cases h : more n
    · have ok : Wasm.signedDone (sfinal k (next n).toInt) := by
        rw [sfinal] at fits
        rw [step]
        exact fits
      rw [ite_eq_left h,ite_eq_right (cont.mp h),ih _ ok,step]
      rfl
    · have stop : -64 ≤ n.toInt ∧ n.toInt < 64 := Classical.byContradiction (fun hn => h (cont.mpr hn))
      rw [ite_eq_right h,ite_eq_left stop]

theorem signed_bytes (n : W) : signed 4 n = some (sint n) :=
  signed_loop 4 n (Wasm.sfits _ (BitVec.le_toInt n) BitVec.toInt_lt)

def tag : Op → Nat
  | .add => 3 | .sub => 4 | .mul => 5 | .band => 6 | .bor => 7 | .bxor => 8
  | .eq => 9 | .ne => 10 | .lt => 11 | .le => 12 | .gt => 13 | .ge => 14

def opcode (t : Nat) :=
  if t ≤ 5 then 0x6a + (t-3) else if t ≤ 8 then 0x71 + (t-6)
  else if t ≤ 10 then 0x46 + (t-9) else if t == 11 then 0x49
  else if t == 12 then 0x4d else if t == 13 then 0x4b else 0x4f

theorem opcodes (op : Op) : opcode (tag op) = Wasm.opcode op := by cases op <;> rfl

def getLocal (i : Nat) : Data := 0x20 :: uint i

def record : Inst → Option Data
  | .word n => (signed 4 n).map (0x41 :: ·)
  | .boolean b => (signed 4 (bit b)).map (0x41 :: ·)
  | .select c a b => some (getLocal a ++ getLocal b ++ getLocal c ++ [0x1b])
  | .binary op a b => some (getLocal a ++ getLocal b ++ [opcode (tag op)])
  | .call .. => none

def records : List Inst → Nat → Option Data
  | [], _ => some []
  | i::tail, dst => do
    return (← record i) ++ [0x21] ++ uint dst ++ (← records tail (dst+1))

theorem record_correct (i : Inst) (ok : localInst i) :
    record i = some ((stackCode i).flatMap encode) := by
  cases i <;> simp [record, signed_bytes, opcodes, stackCode, encode, getLocal,
    List.append_assoc, localInst] at *

theorem records_correct (code : List Inst) (dst : Nat) (ok : code.all localInst) :
    records code dst = some ((emitStack code dst).flatMap encode) := by
  induction code generalizing dst with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    rw [records, record_correct i ok.1, ih (dst+1) ok.2, emitStack]
    simp [encode,List.append_assoc]

def guards : List Ty → Nat → Data
  | [], _ => []
  | t::ts, i =>
    (if t == .bit then getLocal i ++ [0x41,1,0x4b,4,0x40,0,11] else []) ++ guards ts (i+1)

theorem guards_correct (types : List Ty) (i : Nat) : guards types i = prologue types i := by
  induction types generalizing i with
  | nil => rfl
  | cons t ts ih => cases t <;> rw [guards, ih] <;> rfl

def assemble (label : Data) (types : List Ty) (code : List Inst) (r : Nat) : Option Data := do
  let n := types.length
  let fn := [1] ++ uint code.length ++ [127] ++ guards types 0 ++
    (← records code n) ++ getLocal r ++ [11]
  let sigSize := 4 + (uint n).length + n
  let expSize := 3 + (uint label.length).length + label.length
  let bodySize := 1 + (uint fn.length).length + fn.length
  return [0,97,115,109,1,0,0,0,1] ++ uint sigSize ++ [1,96] ++ uint n ++
    List.replicate n 127 ++ [1,127,3,2,1,0,7] ++ uint expSize ++ [1] ++
    uint label.length ++ label ++ [0,0,10] ++ uint bodySize ++ [1] ++ uint fn.length ++ fn

theorem assemble_exact (label : Data) (types : List Ty) (code : List Inst) (r : Nat)
    (ok : code.all localInst) :
    assemble label types code r = some (moduleBytes label types code r) := by
  have sigLen : (signature types.length).length =
      4 + (uint types.length).length + types.length := by simp [signature]; omega
  have expLen : (exportData label).length =
      3 + (uint label.length).length + label.length := by simp [exportData,sizePrefix]; omega
  have codeLen (fn : Data) : (codeData fn).length =
      1 + (uint fn.length).length + fn.length := by simp [codeData,sizePrefix]; omega
  rw [assemble,records_correct _ _ ok,guards_correct,moduleBytes]
  simp only [segment,sizePrefix,sigLen,expLen,codeLen]
  simp [body,locals,instructions,encode,signature,exportData,codeData,functions,sizePrefix,
    header,getLocal,List.append_assoc]
  rfl

/-- The assembled image executes the checked schedule in the scalar Wasm
    semantics. Ill-formed Boolean parameters trap in the prologue. -/
theorem stage_correct (label : Data) (types : List Ty) (code : List Inst) (r : Nat)
    {Δ : Ctx} {out : Ty} (name : label.length ≤ 255) (params : types.length ≤ 1000)
    (slots : types.length + code.length ≤ 50000)
    (ok : check noImports code types.length (context types) = some Δ)
    (result : Δ r = some out) :
    ∃ file, assemble label types code r = some file ∧ file = moduleBytes label types code r ∧
      ∀ ρ, runModule label types code.length (instructions code types.length r).length ρ file =
        if admitted ρ types 0 then some (execute noCalls code types.length ρ r) else none := by
  have localCode := (checked_bounds code (arguments types) slots ok).1
  exact ⟨_,assemble_exact _ _ _ _ localCode,rfl,
    fun ρ => module_result label types code r ρ name params slots ok result⟩

end Sator.OperaWasm

#print axioms Sator.OperaWasm.signed_bytes
#print axioms Sator.OperaWasm.stage_correct
