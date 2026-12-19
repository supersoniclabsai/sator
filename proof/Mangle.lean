import Object

/-! Signature-sensitive aliases for calling a compiled object from another
    Sator translation unit. The ordinary C spelling remains available. -/
namespace Sator.Mangle
open Core

def tag : Ty → Char
  | .word => 'u'
  | .bit => 'b'

def strip : Char → Option Ty
  | 'u' => some .word
  | 'b' => some .bit
  | _ => none

def read : List Char → Option (List Ty × List Char)
  | [] => none
  | c :: tail =>
    if c = '_' then some ([], tail)
    else do
      let t ← strip c
      let (ts, label) ← read tail
      pure (t :: ts, label)

def alias (s : String) (args : List Ty) (out : Ty) :=
  String.ofList ("stl_".toList ++ tag out :: (args.map tag ++ '_' :: s.toList))

def decode (s : String) := read (s.toList.drop 4)

theorem round (ts : List Ty) (s : List Char) :
    read (ts.map tag ++ '_' :: s) = some (ts, s) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [tag, read, strip, ih]

theorem decoded (s : String) (args : List Ty) (out : Ty) :
    decode (alias s args out) = some (out :: args, s.toList) := by
  unfold decode alias
  rw [String.toList_ofList]
  exact round (out :: args) s.toList

theorem distinguishes (s t : String) (xs ys : List Ty) (a b : Ty) :
    alias s xs a = alias t ys b ↔ s = t ∧ xs = ys ∧ a = b := by
  constructor
  · intro same
    have eq := congrArg decode same
    rw [decoded, decoded] at eq
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at eq
    exact ⟨by simpa using congrArg String.ofList eq.2, eq.1.2, eq.1.1⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

theorem separate (s t : String) (ts : List Ty) (a : Ty) :
    alias s ts a ≠ Interop.exported t := by
  intro same
  have neq := congrArg (fun x : String => x.toList[2]?) same
  simp [alias,Interop.exported,String.toList_append] at neq

#print axioms decoded
#print axioms distinguishes
#print axioms separate
end Sator.Mangle
