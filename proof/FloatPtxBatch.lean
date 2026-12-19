import FloatPtxFile

/-! Logical batch interface for binary64 kernels. Each cell is an aligned
    64-bit word. Addresses are relative to separate input/output buffers. -/
namespace Sator.FloatSource.Gpu
open WasmBytes Binary64

def column (data : Nat → Bits) (count lane arity : Nat) : List Nat :=
  (List.range arity).map fun i => (data (count*i + lane)).toNat

-- The two wide multiply-adds in the prologue use this relative offset.
theorem address {count i lane : Nat} (size : count < 2^32) (arg : i < 64)
    (active : lane < count) :
    lane * 8 + count * (8 * i) = (count*i + lane) * 8 ∧
    (count*i + lane) * 8 + 8 ≤ 2^64 := by
  have cap := Nat.mul_le_mul_left count (show i ≤ 63 by omega)
  rw [Nat.add_mul, Nat.mul_comm 8 i, ← Nat.mul_assoc]
  omega

theorem uniqueCell {count a b i j : Nat} (ha : a < count) (hb : b < count)
    (same : count*i + a = count*j + b) : i = j ∧ a = b := by
  have aux (x y : Nat) (lt : x < y) : count*x + count ≤ count*y := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left count lt
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := aux i j h
    omega
  · subst j
    omega
  · have := aux j i h
    omega

def laneResult (name : String) (wasm image : Data) (count : Nat)
    (data old : Nat → Bits) (lane : Nat) : Option Bits := do
  if lane ≥ count then return old lane
  let p ← schedule name wasm
  guard (file name p == some image)
  let f ← p.methods[p.entry]?
  run p (column data count lane f.args.length)

private theorem arity {p : Program} {xs : List Nat} {v : Bits} (ok : run p xs = some v) :
    ∃ f, p.methods[p.entry]? = some f ∧ f.args.length = xs.length := by
  cases h : p.methods[p.entry]? with
  | none => simp [run,h] at ok
  | some f =>
    refine ⟨f,rfl,?_⟩
    apply Classical.byContradiction
    intro bad
    simp [run,h,bad,guard] at ok
    change (none : Option Bits) = some v at ok
    contradiction

/-- A batch needs a verdict on every active input, even for identical code.
    Inactive lanes preserve their original output, including an empty batch. -/
theorem batch {sources contracts : List String} {name : String} {wasm image : Data}
    {count : Nat} {data : Nat → Bits} {cs : Nat → Candidate}
    {inputs : Nat → List String} {out : Nat → String}
    (review : ∀ i, i < count → Direct ⟨sources,contracts,name,inputs i⟩ (cs i) (out i) wasm image)
    (layout : ∀ i, i < count → column data count i (cs i).args.length = (cs i).args)
    (old : Nat → Bits) :
    laneResult name wasm image count data old =
      fun i => some (if i < count then raw (Machine.expected (cs i)) else old i) := by
  funext i
  by_cases active : i < count
  · obtain ⟨_,_,_,_,_,_,_,p,plan,text,executed⟩ := sound (review i active)
    obtain ⟨f,entry,n⟩ := arity executed
    simp [laneResult,active,Nat.not_le.mpr active,plan,text,guard,entry,n,layout i active,executed]
  · simp [laneResult,active,Nat.le_of_not_lt active]

#print axioms batch
end Sator.FloatSource.Gpu
