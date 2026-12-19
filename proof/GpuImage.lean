import Std

/-! Admission of a native CUDA object and publication of the ordered work.
    The external assembler's correctness is an explicit condition. -/
namespace Sator.GpuImage

abbrev File := List Nat
structure Header where
  magic : File
  kind : File
  sm : Option Nat

def architecture (bs : File) : Option Nat :=
  match bs[7]?, bs[8]? with
  | some 51, some 7 => bs[48]?
  | some 65, some 8 => bs[49]?
  | _, _ => none

def read (bs : File) : Header :=
  ⟨bs.take 7,(bs.drop 16).take 4,architecture bs⟩

def accepts (gpu : Nat) (bs : File) : Bool :=
  decide (64 ≤ bs.length) &&
  ((read bs).magic == [127,69,76,70,2,1,1]) &&
  ((read bs).kind == [2,0,190,0]) &&
  ((read bs).sm == some gpu)

theorem checked {gpu : Nat} {bs : File} (ok : accepts gpu bs) :
    64 ≤ bs.length ∧ bs.take 7 = [127,69,76,70,2,1,1] ∧
    (bs.drop 16).take 4 = [2,0,190,0] ∧ architecture bs = some gpu := by
  simpa [accepts,read,and_assoc] using ok

theorem layout {gpu : Nat} {bs : File} (ok : accepts gpu bs) :
    (bs[7]? = some 51 ∧ bs[8]? = some 7 ∧ bs[48]? = some gpu) ∨
    (bs[7]? = some 65 ∧ bs[8]? = some 8 ∧ bs[49]? = some gpu) := by
  have h := (checked ok).2.2.2
  unfold architecture at h
  split at h <;> simp_all

theorem one_arch {a b : Nat} {bs : File} (x : accepts a bs) (y : accepts b bs) : a = b := by
  exact Option.some.inj ((checked x).2.2.2.symm.trans (checked y).2.2.2)

structure Image where
  source : File
  gpu : Nat
  bytes : File

def request (asm : Nat → File → Option File) (gpu : Nat) (ptx : File) : Option Image := do
  let bs ← asm gpu ptx
  if accepts gpu bs then some ⟨ptx,gpu,bs⟩ else none

theorem associated (asm : Nat → File → Option File) {gpu : Nat} {ptx : File} {im : Image}
    (h : request asm gpu ptx = some im) :
    im.source = ptx ∧ im.gpu = gpu ∧ asm gpu ptx = some im.bytes ∧ accepts gpu im.bytes := by
  cases result : asm gpu ptx with
  | none => simp [request,result] at h
  | some bs =>
    by_cases ok : accepts gpu bs <;> simp [request,result,ok] at h
    subst im
    exact ⟨rfl,rfl,rfl,ok⟩

def observe (run : Nat → File → α → Option β) (im : Image) (x : α) :=
  run im.gpu im.bytes x

theorem preserves {asm : Nat → File → Option File} {gpu : Nat} {ptx : File} {im : Image}
    (h : request asm gpu ptx = some im) (run : Nat → File → α → Option β)
    (spec : File → α → Option β)
    (implements : ∀ bs, asm gpu ptx = some bs → ∀ x, run gpu bs x = spec ptx x) (x : α) :
    observe run im x = spec ptx x := by
  obtain ⟨_,arch,output,_⟩ := associated asm h
  rw [observe,arch,implements _ output]

def schedule : List (α → Option α) → α → Option α
  | [], buffer => some buffer
  | stage :: tail, buffer => (stage buffer).bind (schedule tail)

theorem ordered (stages : List (α → Option α)) (left right : α)
    (equal : left = right) : schedule stages left = schedule stages right := by rw [equal]

theorem abort (before after : List (α → Option α)) (bad : α → Option α)
    (buffer : α) (h : ∀ x, bad x = none) :
    schedule (before ++ bad :: after) buffer = none := by
  induction before generalizing buffer with
  | nil => simp [schedule,h]
  | cons f fs ih => cases ok : f buffer <;> simp [schedule,ok,ih]

def publish (old : α) (submit : Option α) (finished : Bool) :=
  if finished then submit.getD old else old

theorem atomic (old : α) (candidate : Option α) (finished : Bool)
    (failed : candidate = none ∨ finished = false) :
    publish old candidate finished = old := by
  rcases failed with h|h <;> simp [publish,h]

#print axioms checked
#print axioms layout
#print axioms one_arch
#print axioms associated
#print axioms preserves
#print axioms abort
#print axioms atomic
end Sator.GpuImage
