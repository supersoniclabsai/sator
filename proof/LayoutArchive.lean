import Std

/-! Sizes and representation of the deterministic, single-disk stored ZIP. -/
namespace Sator.LayoutArchive

def byte (x : Nat) := x % 256

def le16 (x : Nat) := byte x + byte (x / 256) * 256

def le32 (x : Nat) := le16 x + le16 (x / 65536) * 65536

theorem unpack16 (x : Nat) : le16 x = x % 65536 := by
  unfold le16 byte
  omega

theorem unpack32 (x : Nat) (h : x < 2 ^ 32) : le32 x = x := by
  rw [le32, unpack16, unpack16]
  omega

theorem timestamp : ((2026-1980) * 512 + 1 * 32 + 1 : Nat) = 0x5c21 := by decide

def allowed (c : Nat) : Prop :=
  (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122) ∨ (48 ≤ c ∧ c ≤ 57) ∨
    c = 45 ∨ c = 46 ∨ c = 95

theorem flat (c : Nat) (h : allowed c) :
    0 < c ∧ c < 128 ∧ c ≠ 47 ∧ c ≠ 92 ∧ c ≠ 58 := by
  unfold allowed at h
  omega

def unpack (x : Nat) : List Nat :=
  [byte (x / 16777216), byte (x / 65536), byte (x / 256), byte x]

def name (a b c d : Nat) :=
  (unpack a ++ unpack b ++ unpack c ++ unpack d).filter (· != 0)

theorem name_length (a b c d : Nat) : (name a b c d).length ≤ 16 := by
  unfold name
  exact List.length_filter_le _ _

structure Member where
  names : Nat
  size : Nat

def Member.valid (m : Member) : Prop :=
  0 < m.names ∧ m.names ≤ 16 ∧ 0 < m.size ∧ m.size ≤ 33554432

def localSize (m : Member) := 30 + m.names + m.size
def directorySize (m : Member) := 46 + m.names

def body (ms : List Member) := (ms.map localSize).sum
def directory (ms : List Member) := (ms.map directorySize).sum
def payload (ms : List Member) := (ms.map Member.size).sum
def archive (ms : List Member) := body ms + directory ms + 22

theorem minimum (m : Member) (h : m.valid) : 101 ≤ archive [m] := by
  unfold Member.valid at h
  simp [archive, body, directory, localSize, directorySize]
  omega

theorem append (ms : List Member) (m : Member) :
    archive (ms ++ [m]) = archive ms + 76 + 2 * m.names + m.size := by
  simp [archive, body, directory, localSize, directorySize]
  omega

theorem payload_bound (ms : List Member) : payload ms ≤ body ms := by
  induction ms with
  | nil => simp [payload, body]
  | cons m ms ih =>
    simp [payload, body, localSize] at *
    omega

-- Insert a file after a prefix. The data immediately follows its name.
-- Its central record starts after the whole body and the prefix directory.
theorem intervals (before after : List Member) (m : Member) :
    let all := before ++ m :: after
    let start := body before
    let data := start + 30 + m.names
    let central := body all + directory before
    data + m.size = start + localSize m ∧
    data + m.size ≤ body all ∧ body all ≤ central ∧
    central + directorySize m ≤ archive all - 22 := by
  simp [body, directory, archive, localSize, directorySize]
  omega

theorem safe_append (ms : List Member) (m : Member) (cap : Nat)
    (used : archive ms ≤ cap) (limit : cap ≤ 33554432) (h : m.valid) :
    archive ms + 76 + 2 * m.names + m.size < 2^32 ∧
    (archive ms + 76 + 2 * m.names + m.size ≤ cap ↔ archive (ms ++ [m]) ≤ cap) ∧
    (archive (ms ++ [m]) ≤ cap → 1217 + payload ms + m.size ≤ 1217 + cap) := by
  rw [append]
  have := payload_bound ms
  unfold Member.valid at h
  unfold archive at *
  omega

theorem slots (k j : Nat) (hk : k < 64) (hj : j < 16) :
    1 + 19 * k + 3 + j < 1217 := by omega

theorem field_widths (ms : List Member) (fit : archive ms ≤ 33554432)
    (limit : ms.length ≤ 64) :
    le16 ms.length = ms.length ∧ le32 (body ms) = body ms ∧
    le32 (directory ms) = directory ms := by
  unfold archive at fit
  rw [unpack16, Nat.mod_eq_of_lt (show ms.length < 65536 by omega),
      unpack32 _ (by omega), unpack32 _ (by omega)]
  simp

end Sator.LayoutArchive
