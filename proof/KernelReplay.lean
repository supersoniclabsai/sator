import KernelLinearBounds
import KernelDecode

/-! A self-hosting verdict checks the original translation, recovers the
    instructions from the supplied module and runs them on the requested
    entry name and original source. No host Wasm engine or plugin executes. -/
namespace Sator.KernelSource.Web.Machine
open WasmBytes

deriving instance DecidableEq for Ty
deriving instance DecidableEq for Inst
deriving instance DecidableEq for Method

def budget := 64000000

def replay (src : String) (file : Data) : R Nat :=
  if src.utf8ByteSize + 8 > 131072 then .error "oversize compiler source"
  else
    match read src with
    | .error e => .error e
    | .ok book =>
      match book.findIdx? (·.name == "compile") with
      | none => .error "compiler entry must be compile"
      | some id =>
        match translate book book with
        | .error e => .error e
        | .ok methods =>
          if image methods "compile" id == file then
            match decodeImage methods file with
            | none => .error "compiler Wasm decoding failed or method limit exceeded"
            | some decoded =>
              if decoded = methods then
                match invoke decoded id (request src "compile") budget with
                | none => .error "compiler replay trapped, exceeded limits or violated the vector ABI"
                | some bytes =>
                  if bytes == file then .ok book.length
                  else .error "compiler did not reproduce its own Wasm"
              else .error "decoded kernel instructions disagree with source"
          else .error "kernel Wasm artifact mismatch"

theorem replay_sound {src : String} {file : Data} {count : Nat}
    (ok : replay src file = .ok count) :
    check src "compile" file = .ok count ∧
    ∃ book methods id,
      read src = .ok book ∧ book.length = count ∧
      book.findIdx? (·.name == "compile") = some id ∧
      Linked book book methods ∧ image methods "compile" id = file ∧
      decodeImage methods file = some methods ∧
      invoke methods id (request src "compile") budget = some file := by
  unfold replay at ok
  split at ok
  · contradiction
  rename_i size
  split at ok
  · contradiction
  rename_i book hr
  split at ok
  · contradiction
  rename_i id hi
  split at ok
  · contradiction
  rename_i methods ht
  split at ok
  case isFalse => contradiction
  rename_i canonical
  split at ok
  · contradiction
  rename_i decoded hd
  split at ok
  case isFalse => contradiction
  rename_i same
  subst decoded
  split at ok
  · contradiction
  rename_i bytes run
  split at ok
  case isFalse => contradiction
  rename_i fixed
  have imageEq := beq_iff_eq.mp canonical
  have countEq := Except.ok.inj ok
  rw [beq_iff_eq.mp fixed] at run
  refine ⟨?_,book,methods,id,hr,countEq,hi,translate_sound ht,imageEq,hd,run⟩
  have bound : (src.utf8ByteSize + "compile".utf8ByteSize + 1 > 131072 ||
      "compile" == "memory") = false := by
    change (decide (src.utf8ByteSize + 7 + 1 > 131072) || false) = false
    simp [size]
  simp only [check,bound,Bool.false_eq_true,ite_false,hr,hi,ht,canonical,ite_true,countEq]

/-- The very methods decoded from the supplied bytes reproduce them
    under the explicit linear-memory semantics. -/
theorem linear_replay {src : String} {file : Data} {count : Nat}
    (ok : replay src file = .ok count) :
    check src "compile" file = .ok count ∧
    ∃ book methods id,
      read src = .ok book ∧ book.length = count ∧
      book.findIdx? (·.name == "compile") = some id ∧
      Linked book book methods ∧ image methods "compile" id = file ∧
      decodeImage methods file = some methods ∧
      Linear.emit methods id (request src "compile") budget = some file := by
  simpa only [Linear.emit_eq] using replay_sound ok

#print axioms linear_replay
end Sator.KernelSource.Web.Machine
