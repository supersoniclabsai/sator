import FloatElf

/-! Facts about the on-disk encoding. rel32 targets below the current
    PC use two's complement. A successful file has one 64-byte block
    per flat instruction and fits the binary64 reviewer's byte limit. -/
namespace Sator.FloatSource.Native
open WasmBytes

theorem read32 (n : Nat) (before after : Data) :
    X64.unpack (before ++ little 4 n ++ after) before.length 4 = n % 2^32 := by
  have lit : little 4 n = [n % 256,n / 256 % 256,n / 65536 % 256,n / 16777216 % 256] := by
    change [n / 1 % 256,n / 256 % 256,n / 65536 % 256,n / 16777216 % 256] = _
    rw [Nat.div_one]
  simp [X64.unpack,lit]
  omega

theorem relative_target (pos pc : Nat) (before opcode after : Data)
    (src : pos + before.length + opcode.length + 4 < 2^32)
    (dst : address pc < 2^32) :
    X64.relative pos (before ++ branch (pos + before.length) opcode (address pc) ++ after)
      (before.length + opcode.length) = some pc := by
  let next := pos + before.length + opcode.length + 4
  have de : displacement next (address pc) < 2^32 := Nat.mod_lt _ (by decide)
  unfold X64.relative branch
  rw [← List.append_assoc, ← List.length_append, read32, Nat.mod_eq_of_lt de,
      List.length_append, ← Nat.add_assoc, relocate _ _ src dst]
  have ok : (address pc ≥ 384 && address pc % 64 == 0) = true := by
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      unfold address
      omega
    · apply beq_iff_eq.mpr
      unfold address
      omega
  unfold X64.destination
  rw [ok]
  change some (address pc / 64 - 6) = some pc
  congr 1
  unfold address
  omega

private theorem padded (code bytes : Data)
    (ok : (do
      guard (code.length ≤ 64)
      pure (code ++ List.replicate (64-code.length) 0x90)) = some bytes) :
    bytes.length = 64 := by
  by_cases h : code.length ≤ 64
  · simp [guard,h] at ok
    rw [← ok,List.length_append,List.length_replicate]
    omega
  · simp [guard,h] at ok
    change none = some bytes at ok
    contradiction

theorem block_length {pc : Nat} {ins : Circuit.Instruction} {bytes : Data}
    (ok : block pc ins = some bytes) : bytes.length = 64 := by
  unfold block at ok
  obtain ⟨_,_,emitted⟩ := Option.bind_eq_some_iff.mp ok
  exact padded _ _ emitted

theorem prelude_length (p : Circuit.Program) : (prelude p).length = 384 := by
  simp [prelude,header,little,show launcher.length = 201 from rfl]

private theorem body_length (ins : List (Circuit.Instruction × Nat)) (blocks : List Data)
    (ok : ins.mapM (fun (item,i) => block i item) = some blocks) :
    blocks.flatten.length = 64 * ins.length := by
  induction ins generalizing blocks with
  | nil =>
    simp at ok
    simp [ok]
  | cons hd tl ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨head,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,t,eq⟩ := Option.bind_eq_some_iff.mp rest
    change some (head::tail) = some blocks at eq
    cases eq
    rw [List.flatten_cons,List.length_append,block_length h,ih tail t,List.length_cons]
    omega

theorem file_length {p : Circuit.Program} {image : Data} (ok : file p = some image) :
    image.length = address p.rom.size ∧ image.length ≤ 1048576 := by
  unfold file at ok
  obtain ⟨_,bound,encoded⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨blocks,h,eq⟩ := Option.bind_eq_some_iff.mp encoded
  change some (prelude p ++ blocks.flatten) = some image at eq
  cases eq
  have size := body_length _ blocks h
  simp only [List.length_zipIdx,Array.length_toList] at size
  rw [List.length_append,prelude_length,size]
  refine ⟨by rw [address,Nat.mul_comm],?_⟩
  by_cases limit : p.rom.size ≤ 16378
  · omega
  · simp [guard,limit] at bound

#print axioms relative_target
#print axioms file_length
end Sator.FloatSource.Native
