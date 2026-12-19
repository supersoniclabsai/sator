import KernelReplay

/-! Generate the initial compiler without an existing executable or host
    code generator. Run OPERA's original source in the Lean machine, then
    require canonical translation and replay of the resulting bytes. -/
namespace Sator.KernelSource.Web.Machine
open WasmBytes

def generate (src : String) : R Data := do
  if src.utf8ByteSize + 8 > 131072 then throw "oversize compiler source"
  let ds ← read src
  let some id := ds.findIdx? (·.name == "compile") | throw "missing compile entry"
  let methods ← translate ds ds
  let some data := invoke methods id (request src "compile") budget
    | throw "compiler generation trapped, exceeded limits or violated the vector ABI"
  return data

def seed (src : String) : R (Nat × Data) :=
  match generate src with
  | .error e => .error e
  | .ok file =>
    match replay src file with
    | .error e => .error e
    | .ok count =>
      if file.all (· < 256) then .ok (count,file) else .error "invalid compiler bytes"

theorem seed_sound {src : String} {count : Nat} {file : Data}
    (ok : seed src = .ok (count,file)) :
    generate src = .ok file ∧ replay src file = .ok count ∧
    (file.map UInt8.ofNat).map UInt8.toNat = file := by
  unfold seed at ok
  split at ok
  · contradiction
  rename_i bytes generated
  split at ok
  · contradiction
  rename_i n checked
  split at ok
  case isFalse => contradiction
  rename_i bound
  cases ok
  refine ⟨generated,checked,?_⟩
  rw [List.map_map]
  apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
  intro x hx
  have small : x < 256 := of_decide_eq_true (List.all_eq_true.mp bound x hx)
  change (UInt8.ofNat x).toNat = x
  exact Nat.mod_eq_of_lt small

end Sator.KernelSource.Web.Machine
