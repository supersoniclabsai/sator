import FloatSlotDevice

namespace Sator.FloatSource.Circuit.Local
open Primitive Binary64 Machine.Formula

def accepts (p : Program) (n : Nat) (ops : List Slots.Cmd) : Bool :=
  match p.rom[p.entry]? with
  | some ⟨0xf0,h⟩ => p.params == [0x7c,0x7c] && h.toNat / 2^24 == 2 &&
      h.toNat / 2^16 % 256 == 4+n && window p.rom (h.toNat % 65536) (Slots.body target ops)
  | _ => false

theorem run_ok {p : Program} {n : Nat} {ops : List Slots.Cmd} {e : Expr}
    (ok : accepts p n ops) (bound : n ≤ 95) (size : ops.length ≤ 512)
    (ran : Slots.run ops (Slots.start n) = some e) (x y : Bits) :
    run p [x.toNat,y.toNat] = some (observe (value x y e)) := by
  unfold accepts at ok
  split at ok
  all_goals try contradiction
  rename_i h header
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨params,arity⟩,slots⟩,code⟩ := ok
  have start : step p.rom ⟨p.entry,0,#[x,y],[]⟩ =
      some (.inr ⟨h.toNat % 65536,0,#[x,y] ++ Array.replicate (4+n) 0,[]⟩) := by
    simp only [step,header]
    change issue ⟨0xf0,h⟩ ⟨p.entry,0,#[x,y],[]⟩ = _
    simp [issue,arity,slots,guard,show 0 < 4+n by omega,show 2+(4+n) ≤ 1024 by omega]
  simp [run,params,guard,x.isLt,y.isLt,bits]
  rw [execute,start]
  exact rules.program bound size ran x y _ _ code

#print axioms run_ok
end Sator.FloatSource.Circuit.Local

namespace Sator.FloatSource.X64.Local
open Primitive Binary64 Machine.Formula

def accepts (image : Bytes) (n : Nat) (ops : List Slots.Cmd) : Bool :=
  match decode image 2 with
  | none => false
  | some (ip,code) =>
    match code[ip]? with
    | some (.enter back reserve slots start) =>
      back == 16 && reserve == 8*(4+n) && slots == 4+n && unpack image 152 8 == 0 &&
        window code start (Slots.body target ops)
    | _ => false

theorem run_ok {image : Bytes} {n : Nat} {ops : List Slots.Cmd} {e : Expr}
    (ok : accepts image n ops) (bound : n ≤ 95) (size : ops.length ≤ 512)
    (ran : Slots.run ops (Slots.start n) = some e) (x y : Bits) :
    run image [x.toNat,y.toNat] = some (observe (value x y e)) := by
  unfold accepts at ok
  split at ok
  · contradiction
  rename_i ip code decoded
  split at ok
  all_goals try contradiction
  rename_i back reserve slots start header
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,mask⟩,seq⟩ := ok
  have entered : execute code 2000000 ⟨ip,0,#[x,y],[]⟩ =
      execute code 1999999 ⟨start,0,#[x,y] ++ Array.replicate (4+n) 0,[]⟩ := by
    have startEq : step (.enter 16 (8*(4+n)) (4+n) start) ⟨ip,0,#[x,y],[]⟩ =
        some (.inr ⟨start,0,#[x,y] ++ Array.replicate (4+n) 0,[]⟩) := by
      simp [step,guard,show 2+(4+n) ≤ 1024 by omega]
    rw [execute]
    simp only [header,Option.bind_eq_bind,Option.bind_some,startEq]
  have found : decode image [x.toNat,y.toNat].length = some (ip,code) := decoded
  rw [run,mask,found,launch_ok,entered]
  exact rules.program bound size ran x y code start seq

#print axioms run_ok
end Sator.FloatSource.X64.Local
