import Tiles
import SignedWords
import NaturalInduction

/-! A U32 stream may have block totals of a different type. Regroup the
    block results only after selecting the corresponding addition. -/
namespace Sator.KernelTileSum
open Kernel Tiles

variable {α : Type} {w : Nat}

/-- Combine each contiguous group locally and then join the partial sums. -/
def grouped (add : α → α → α) (zero : α) (parts : List (List α)) :=
  (parts.map (fun part => part.foldl add zero)).foldl add zero

theorem join (add : α → α → α) (zero : α)
    (combine : ∀ xs ys : List α, ∀ init : α,
      (xs ++ ys).foldl add init = add (xs.foldl add init) (ys.foldl add zero))
    (parts : List (List α)) :
    grouped add zero parts = parts.flatten.foldl add zero := by
  have aux (ps : List (List α)) (init : α) :
      (ps.map (fun part => part.foldl add zero)).foldl add init =
        ps.flatten.foldl add init := by
    induction ps generalizing init with
    | nil => rfl
    | cons x xs ih =>
      have eq := combine [] x init
      simp only [List.nil_append, List.foldl_nil] at eq
      rw [List.map_cons, List.foldl_cons, List.flatten_cons, List.foldl_append, ih, ← eq]
  exact aux parts zero

theorem words (produce : Nat → Word) (consume : Consumer (BitVec w))
    (n blocks width : Nat) (parts : List (List (BitVec w)))
    (plan : parts.flatten = dispatch produce consume n blocks width) :
    grouped (· + ·) 0 parts =
      (eager produce consume n blocks width).foldl (· + ·) 0 := by
  rw [join _ _ SignedWords.combine, plan, guarded]

/-- Read signed totals as unsigned words at their own width. -/
def store (x : BitVec w) := BitVec.ofInt w x.toInt

theorem signed (produce : Nat → Word) (consume : Consumer (BitVec w))
    (n blocks width : Nat) (parts : List (List (BitVec w)))
    (plan : parts.flatten = dispatch produce consume n blocks width) :
    (grouped (· + ·) 0 (parts.map (List.map store))).toInt =
      ((eager produce consume n blocks width).foldl (· + ·) 0).toInt := by
  apply congrArg BitVec.toInt
  apply words
  rw [map_chunks, plan]
  have h : @store w = id := funext SignedWords.encoding
  rw [h, List.map_id]

theorem naturals (produce : Nat → Word) (consume : Consumer Nat)
    (n blocks width : Nat) (parts : List (List Nat))
    (plan : parts.flatten = dispatch produce consume n blocks width) :
    grouped (· + ·) 0 parts =
      (eager produce consume n blocks width).foldl (· + ·) 0 := by
  rw [join _ _ NaturalInduction.combine, plan, guarded]

theorem negative_partial :
    (grouped (· + ·) 0 [[store (-3 : BitVec 32)], [], [store 1]]).toInt = -2 ∧
    (grouped (· + ·) 0 [[store (-3 : BitVec 64)], [], [store 1]]).toInt = -2 := by
  decide

theorem beyond_machine :
    grouped Nat.add 0 [[2^64 - 1], [], [2, 3]] = 2^64 + 4 := by decide

#print axioms join
#print axioms words
#print axioms signed
#print axioms naturals
#print axioms negative_partial
#print axioms beyond_machine

end Sator.KernelTileSum
