import KernelInvocation

/-! Reproduce a particular compilation using the supplied compiler Wasm.
    The compiler must agree with its own reviewed source and reproduce
    itself. Independently check its output against the client's source.
    Neither one of these conditions is sufficient on its own. -/
namespace Sator.KernelSource.Web.Machine.Compilation
open WasmBytes

def produce (compiler : String) (seed : Data) (src name : String) : Option Data := do
  guard (src.utf8ByteSize + name.utf8ByteSize + 1 ≤ 131072 && name != "memory")
  let .ok decls := read compiler | none
  let some id := decls.findIdx? (·.name == "compile") | none
  let .ok expected := translate decls decls | none
  let code ← decodeImage expected seed
  invoke code id (request src name) budget

def Generates (compiler : String) (seed : Data) (src name : String) (imageBytes : Data) : Prop :=
  ∃ decls methods id,
    read compiler = .ok decls ∧ decls.findIdx? (·.name == "compile") = some id ∧
    Linked decls decls methods ∧ image methods "compile" id = seed ∧
    decodeImage methods seed = some methods ∧
    invoke methods id (request compiler "compile") budget = some seed ∧
    invoke methods id (request src name) budget = some imageBytes

def certify (compiler : String) (seed : Data) (src name : String) (wasm : Data) : R Unit :=
  match replay compiler seed with
  | .error e => .error ("compiler replay failed: " ++ e)
  | .ok _ =>
    match produce compiler seed src name with
    | none => .error "compiler rejected kernel or exceeded replay limits"
    | some bytes =>
      if bytes == wasm then .ok () else .error "compiler produced a different kernel Wasm"

theorem sound {compiler src name : String} {seed wasm : Data}
    (ok : certify compiler seed src name wasm = .ok ()) :
    Generates compiler seed src name wasm := by
  unfold certify at ok
  split at ok
  · contradiction
  rename_i n replayed
  split at ok
  · contradiction
  rename_i file built
  split at ok
  case isFalse => contradiction
  rename_i same
  rw [beq_iff_eq.mp same] at built
  obtain ⟨_,book,methods,id,readOK,_,entry,linked,img,decoded,fixed⟩ := replay_sound replayed
  refine ⟨book,methods,id,readOK,entry,linked,img,decoded,fixed,?_⟩
  have translated : translate book book = .ok methods := by
    suffices ∀ ds ms, Linked book ds ms → translate book ds = .ok ms from this _ _ linked
    intro ds ms h
    induction h with
    | nil => rfl
    | cons head _ ih => simp [translate,head,ih]
  unfold produce at built
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp built
  simpa [readOK,entry,translated,decoded] using ran

theorem checked {compiler src name : String} {seed wasm : Data} {count : Nat}
    (compilerOK : certify compiler seed src name wasm = .ok ())
    (kernelOK : check src name wasm = .ok count) :
    Generates compiler seed src name wasm ∧
    ∃ book methods id, read src = .ok book ∧ book.length = count ∧
      book.findIdx? (·.name == name) = some id ∧
      Linked book book methods ∧ image methods name id = wasm :=
  ⟨sound compilerOK,check_sound kernelOK⟩

theorem executed {compiler src name : String} {seed wasm input output : Data} {count : Nat}
    (compilerOK : certify compiler seed src name wasm = .ok ())
    (kernelOK : Invocation.verify src name wasm input output = .ok count) :
    Generates compiler seed src name wasm ∧ Invocation.Accepted src name wasm input output count :=
  ⟨sound compilerOK,Invocation.sound kernelOK⟩

theorem Generates.linear {compiler src name : String} {seed wasm : Data}
    (ok : Generates compiler seed src name wasm) :
    ∃ decls methods id,
      read compiler = .ok decls ∧ decls.findIdx? (·.name == "compile") = some id ∧
      Linked decls decls methods ∧ image methods "compile" id = seed ∧
      decodeImage methods seed = some methods ∧
      Linear.emit methods id (request compiler "compile") budget = some seed ∧
      Linear.emit methods id (request src name) budget = some wasm := by
  simpa only [Generates,Linear.emit_eq] using ok

#print axioms Generates.linear

#print axioms checked
#print axioms executed
end Sator.KernelSource.Web.Machine.Compilation
