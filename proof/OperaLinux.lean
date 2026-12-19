import Verdict

/-! The Linux writer reserves the header and input area, writes the
    body and exit stub, then returns to fill the skipped bytes. Bound the
    canonical image by that allocation, including the cursor at index 0. -/
namespace Sator.OperaLinux
open Core Target X86

def area (ts : List Ty) := 176 + Startup.inputSize false ts

def capacity (ts : List Ty) (count : Nat) := area ts + 30 * count + 89

def chunk (i : Inst) (cached : Option Nat) :=
  match i with
  | .binary op a b => if cached = some a then [X.alu op b] else xcode i
  | _ => xcode i

theorem chunk_size (i : Inst) (cached : Option Nat) :
    ((chunk i cached).flatMap encode).length ≤ 23 := by
  cases i with
  | binary op a b =>
    by_cases h : cached = some a <;> cases op <;>
      simp [chunk,h,xcode,encode,alu,mem,le]
  | _ => simp [chunk,xcode,encode,mem,le]

theorem code_size (code : List Inst) (n r : Nat) (cached : Option Nat) :
    ((Leaf.emitBody code n r cached).flatMap encode).length ≤ 30 * code.length + 7 := by
  induction code generalizing n cached with
  | nil =>
    rw [Leaf.emitBody]
    split <;> simp [encode,mem,le]
  | cons i rest ih =>
    have head := chunk_size i cached
    have tail := ih (n+1) (some n)
    have expand : Leaf.emitBody (i :: rest) n r cached =
        chunk i cached ++ .store n :: Leaf.emitBody rest (n+1) r (some n) := by
      cases i <;> rfl
    rw [expand]
    rw [List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append,
        show (encode (.store n)).length = 7 from rfl,List.length_cons]
    omega

theorem argument_bytes (ts : List Ty) : Startup.argBytes false ts ≤ 88 * ts.length := by
  induction ts with
  | nil => decide
  | cons t ts ih =>
    cases t <;> simp only [Startup.argBytes,Startup.argSize,Bool.false_eq_true,
      ↓reduceIte,List.length_cons] <;> omega

theorem capacity_ok (ts : List Ty) (count : Nat)
    (arity : ts.length ≤ 127) (slots : ts.length + count ≤ 1008) :
    capacity ts count ≤ 37898 := by
  have h := argument_bytes ts
  simp only [capacity,area,Startup.inputSize,Bool.false_eq_true,↓reduceIte]
  omega

theorem fits (ts : List Ty) (b : Laws.Body) :
    (Startup.file false ts (ts.length + b.code.length) (Certificate.machineBytes b)).length + 1 ≤
      capacity ts b.code.length := by
  have h : (Certificate.machineBytes b).length ≤ 30 * b.code.length + 7 :=
    code_size b.code b.arity b.output none
  rw [Startup.file,ImageBytes.executable_size,Startup.total_size]
  simp only [capacity,area,Bool.false_eq_true,↓reduceIte]
  omega

theorem accepted_size {i : Verdict.Input} {book : VerifySource.Book}
    {root : VerifySource.Method} {image : List Nat}
    (ok : Verdict.DirectElf i book root image) :
    image.length + 1 ≤ capacity root.types root.body.code.length ∧
    capacity root.types root.body.code.length ≤ 37898 := by
  have gate := ok.2.2.1
  simp only [Verdict.elfGate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at gate
  obtain ⟨⟨⟨⟨_,slots⟩,arity⟩,_⟩,file⟩ := gate
  rw [file]
  exact ⟨fits _ _,capacity_ok _ _ arity slots⟩

end Sator.OperaLinux
