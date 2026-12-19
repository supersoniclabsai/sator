import X86

/-! The image and textual I/O boundary. A loader must map the validated text
range contiguously and jump to its entry. The OS contract is explicit. -/
namespace Sator.Image
open Core Target X86

structure Segment where
  offset : Nat
  address : Nat
  size : Nat
  writable : Bool
  executable : Bool

def imageValid (s : Segment) (fileSize : Nat) : Prop :=
  s.offset + s.size ≤ fileSize ∧ s.address + s.size < 2^64 ∧
  (s.executable = true → s.writable = false)

def filePos (s : Segment) (pc : Nat) := s.offset + (pc - s.address)

theorem text_address (s : Segment) (fileSize pc : Nat) (v : imageValid s fileSize)
    (on : s.executable = true) (lo : s.address ≤ pc) (hi : pc < s.address + s.size) :
    s.writable = false ∧ s.offset ≤ filePos s pc ∧ filePos s pc < fileSize := by
  refine ⟨v.2.2 on, ?_⟩
  unfold filePos
  have := v.1
  omega

theorem align_pow2 (n a : Nat) (h : a > 0) :
    n ≤ ((n+a-1) / a)*a ∧ ((n+a-1) / a)*a < n + a := by
  have h₁ := Nat.mod_add_div (n+a-1) a
  have h₂ := Nat.mod_lt (n+a-1) h
  rw [Nat.mul_comm a] at h₁
  omega

/-- The command line parser admits a digit exactly while the next accumulator
    is a U32. The bound also implies no 64-bit multiplication overflow. -/
def digit (n d : Nat) : Option Nat :=
  if d < 10 ∧ 10*n + d < 2^32 then some (10*n+d) else none

theorem digit_ok (n d : Nat) (hn : n < 2^32) (hd : d < 10) :
    10*n + d < 2^64 ∧ (digit n d = some (10*n+d) ↔ 10*n+d < 2^32) := by
  constructor
  · omega
  · simp [digit, hd]

theorem decimal_step (n : Nat) (h : 0 < n) :
    n / 10 < n ∧ n % 10 < 10 ∧ n / 10 * 10 + n % 10 = n := by omega

theorem decimal_fits (n : Nat) (h : n < 2^32) :
    n / 10 / 10 / 10 / 10 / 10 / 10 / 10 / 10 / 10 / 10 = 0 := by omega

def rel32 (next target : Int) : Option Int :=
  if -(2^31) ≤ target-next ∧ target-next < 2^31 then some (target-next) else none

theorem branch_lands {pc target delta : Int} (h : rel32 pc target = some delta) :
    pc + delta = target ∧ -(2^31) ≤ delta ∧ delta < 2^31 := by
  unfold rel32 at h
  split at h
  · simp at h
    omega
  · contradiction

/-- Packaging is independent of the contents of the executable preamble. -/
theorem load_payload (head trailer : Bytes) (ins : List X)
    (s : CPU) (valid : ∀ x ∈ ins, fits x) :
    runBytes ins.length ((head ++ ins.flatMap encode ++ trailer).drop head.length) s =
    some (ins.foldl machine s, trailer) := by
  rw [List.append_assoc, List.drop_left]
  exact runs ins s trailer valid

#print axioms load_payload
#print axioms digit_ok
#print axioms decimal_fits
#print axioms text_address
#print axioms align_pow2
#print axioms branch_lands
end Sator.Image
