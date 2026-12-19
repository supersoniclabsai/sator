import KernelAddress

/-! Run the allocation routine up to and including global.set 0. The
    memory model provides writable words within a valid heap. Stop before
    filling elements so the loop is a separate proof obligation. -/
namespace Sator.KernelSource.Web.Heap
open WasmBytes Core Address

structure Reservation where
  memory : Memory
  cursor : W
  saved : W
  rest : Data

def write (mem : Memory) (addr value : W) : Memory :=
  fun x => if x = addr then some value else mem x

def exec (n cursor : W) : Data → Memory → W → List W → Option Reservation
  | 0x20::0::xs, m, p, s => exec n cursor xs m p (n::s)
  | 0x20::2::xs, m, p, s => exec n cursor xs m p (p::s)
  | 0x22::2::xs, m, _, x::s => exec n cursor xs m x (x::s)
  | 0x23::0::xs, m, p, s => exec n cursor xs m p (cursor::s)
  | 0x24::0::xs, m, p, [x] => some ⟨m,x,p,xs⟩
  | 0x41::128::128::128::16::xs, m, p, s => exec n cursor xs m p (33554432::s)
  | 0x41::v::xs, m, p, s =>
    if v < 64 then exec n cursor xs m p (BitVec.ofNat 32 v::s) else none
  | 0x36::2::0::xs, m, p, v::a::s => exec n cursor xs (write m a v) p s
  | 0x6a::xs, m, p, y::x::s => exec n cursor xs m p ((x+y)::s)
  | 0x6b::xs, m, p, y::x::s => exec n cursor xs m p ((x-y)::s)
  | 0x6c::xs, m, p, y::x::s => exec n cursor xs m p ((x*y)::s)
  | 0x76::xs, m, p, y::x::s => exec n cursor xs m p ((x >>> (y.toNat % 32))::s)
  | 0x4f::xs, m, p, y::x::s =>
    exec n cursor xs m p ((if x.toNat ≥ y.toNat then 1 else 0)::s)
  | 4::0x40::0::11::xs, m, p, c::s => if c = 0 then exec n cursor xs m p s else none
  | _, _, _, _ => none

def reserve (body : Data) (m : Memory) (p n : W) : Option Reservation :=
  match readU body with
  | some (len,1::1::0x7f::xs) => if len == xs.length + 3 then exec n p xs m 0 [] else none
  | _ => none

def fillCode : Data := [32,1,4,64,2,64,3,64,32,0,69,13,1,32,2,32,0,65,1,107,34,0,
  16,0,32,1,54,2,0,12,0,11,11,11,32,2,11]

theorem evaluate (m : Memory) (p n : W) (hi : p.toNat ≤ heapEnd) :
    reserve allocate m p n =
    if n.toNat ≥ (heapEnd - p.toNat) / 4 then none
    else some ⟨write m p n,p+(n+1)*4,p,fillCode⟩ := by
  have imageBytes : allocate = [80,1,1,127,32,0,65,128,128,128,16,35,0,34,2,107,65,
      2,118,79,4,64,0,11,32,2,32,0,54,2,0,32,2,32,0,65,1,106,65,4,108,106,36,0,
      32,1,4,64,2,64,3,64,32,0,69,13,1,32,2,32,0,65,1,107,34,0,16,0,32,1,54,2,0,
      12,0,11,11,11,32,2,11] := by decide
  have le : p ≤ (33554432 : W) := hi
  have cmp : ((33554432 - p) >>> ((BitVec.ofNat 32 2).toNat % 32)).toNat =
      (heapEnd - p.toNat) / 4 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_sub_of_le le]
    rfl
  rw [imageBytes]
  simp only [reserve,readU,exec,cmp,fillCode, List.length_cons,List.length_nil,
    show 80 < 128 by decide, show 1 < 64 by decide, show 2 < 64 by decide,
    show 4 < 64 by decide, ite_true, Nat.reduceAdd, Nat.reduceBEq]
  by_cases h : n.toNat ≥ (heapEnd - p.toNat) / 4
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (show (1 : W) ≠ 0 by decide)]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (show (0 : W) = 0 by rfl),
      show BitVec.ofNat 32 1 = (1 : W) by decide, show BitVec.ofNat 32 4 = (4 : W) by decide]

theorem reject (m : Memory) (p n : W) (hi : p.toNat ≤ heapEnd)
    (noSpace : heapEnd < p.toNat + 4*(n.toNat+1)) :
    reserve allocate m p n = none := by
  rw [evaluate m p n hi,ite_eq_left (by omega)]

theorem success (m : Memory) (p n : W) (lo : heapStart ≤ p.toNat)
    (space : p.toNat + 4*(n.toNat+1) ≤ heapEnd) :
    ∃ r, reserve allocate m p n = some r ∧ r.saved = p ∧ r.rest = fillCode ∧
      r.cursor.toNat = p.toNat + 4*(n.toNat+1) ∧ r.cursor.toNat ≤ heapEnd ∧
      r.memory p = some n ∧ (∀ a, a ≠ p → r.memory a = m a) ∧
      ∀ i : W, i.toNat < n.toNat →
        ∃ addr, Address.run checkedAddress r.memory p i = some addr ∧
          p.toNat + 4 ≤ addr.toNat ∧ addr.toNat + 4 ≤ r.cursor.toNat := by
  have hi : p.toNat ≤ heapEnd := by omega
  have enough : n.toNat < (heapEnd - p.toNat) / 4 := by omega
  obtain ⟨_,_,_,bound⟩ := allocation_fits lo hi enough
  have next : (p+(n+1)*4).toNat = p.toNat + 4*(n.toNat+1) := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_add]
    rw [show (1 : W).toNat = 1 by decide, show (4 : W).toNat = 4 by decide]
    rw [Nat.mod_eq_of_lt (show n.toNat + 1 < 2^32 by omega), Nat.mul_comm (n.toNat+1) 4,
        Nat.mod_eq_of_lt (show 4*(n.toNat+1) < 2^32 by omega), Nat.mod_eq_of_lt bound]
  rw [evaluate m p n hi,ite_eq_right (Nat.not_le.mpr enough)]
  have length : write m p n p = some n := by simp [write]
  refine ⟨_,rfl,rfl,rfl,next,by simpa only [next] using space,length,?_,?_⟩
  · intro a ne
    simp [write,ne]
  · intro i inside
    obtain ⟨a,run,_,lower,upper⟩ := Address.access _ _ _ _ length space inside
    exact ⟨a,run,lower,by simpa only [next] using upper⟩

end Sator.KernelSource.Web.Heap
