import FloatArtifact

namespace Sator.FloatSource

structure Request where
  sources : List String
  contracts : List String
  name : String
  inputs : List String

structure Bundle where
  sources : String
  contracts : String
  tree : String
  moduleText : String

structure Candidate where
  program : Program
  id : Nat
  entry : Function
  args : List Nat
  value : Nat

def derive (r : Request) : Except String Candidate := do
  let p ← read r.sources r.contracts
  let id := p.defs.findIdx (·.decl.name == r.name)
  let some f := p.defs[id]? | throw "unknown binary64 entry"
  let some xs := arguments f r.inputs | throw "binary64 argument mismatch"
  let v ← applyMethod p.defs f xs
  return ⟨p,id,f,xs,v⟩

def frame (files : List String) :=
  String.join (files.map fun s => toString s.utf8ByteSize ++ "\n" ++ s)

def binding (r : Request) (d : Bundle) (c : Candidate) : Bool :=
  d.sources == frame r.sources && d.contracts == frame r.contracts &&
  c.entry.decl.name == r.name && d.tree == schedule r.name c.program

def gate (runtime : String) (r : Request) (d : Bundle) (c : Candidate) : Bool :=
  binding r d c && d.moduleText == artifact runtime c.program c.entry c.id &&
    c.program.laws.all (holds c.program c.entry c.args)

def matchesValue (c : Candidate) (observed : String) : Bool :=
  let w := c.entry.decl.ret
  (parseValue w observed).map (observable w) == some (observable w c.value)

def Accepted (runtime : String) (r : Request) (d : Bundle) (c : Candidate) (out : String) : Prop :=
  derive r = .ok c ∧ gate runtime r d c ∧ matchesValue c out

/-- The invocation part of both verdicts. No compiler-produced tree or
    native artifact is needed to determine the program, inputs and value. -/
theorem invocation_sound {r : Request} {c : Candidate} {out : String}
    (origin : derive r = .ok c) (name : c.entry.decl.name = r.name)
    (laws : c.program.laws.all (holds c.program c.entry c.args))
    (seen : matchesValue c out) :
    read r.sources r.contracts = .ok c.program ∧
    c.program.defs[c.id]? = some c.entry ∧ c.entry.decl.name = r.name ∧
    arguments c.entry r.inputs = some c.args ∧
    applyMethod c.program.defs c.entry c.args = .ok c.value ∧
    (parseValue c.entry.decl.ret out).map (observable c.entry.decl.ret) =
      some (observable c.entry.decl.ret c.value) ∧
    ∀ l ∈ c.program.laws, l.decl.args.map Prod.snd = c.entry.decl.args.map Prod.snd ∧
      applyMethod c.program.defs l c.args = .ok 1 := by
  refine ⟨?_,?_,name,?_,?_,beq_iff_eq.mp seen,?_⟩
  case refine_5 =>
    intro l hl
    have h := List.all_eq_true.mp laws l hl
    simp only [holds,Bool.and_eq_true,beq_iff_eq] at h
    refine ⟨h.1,?_⟩
    have value := h.2
    cases e : applyMethod c.program.defs l c.args <;> simp [e, Except.toOption] at value ⊢
    exact value
  all_goals
    simp only [derive,bind,Except.bind] at origin
    repeat split at origin <;> try contradiction
    all_goals cases origin; assumption

/-- Observation only. The typed source tree and generated Rust text are
    fixed independently. Each contract is evaluated at this invocation. -/
theorem accepted_sound {runtime : String} {r : Request} {d : Bundle} {c : Candidate} {out : String}
    (ok : Accepted runtime r d c out) :
    read r.sources r.contracts = .ok c.program ∧
    c.program.defs[c.id]? = some c.entry ∧ c.entry.decl.name = r.name ∧
    arguments c.entry r.inputs = some c.args ∧
    d.sources = frame r.sources ∧ d.contracts = frame r.contracts ∧
    d.tree = schedule r.name c.program ∧
    d.moduleText = artifact runtime c.program c.entry c.id ∧
    applyMethod c.program.defs c.entry c.args = .ok c.value ∧
    (parseValue c.entry.decl.ret out).map (observable c.entry.decl.ret) =
      some (observable c.entry.decl.ret c.value) ∧
    ∀ l ∈ c.program.laws, l.decl.args.map Prod.snd = c.entry.decl.args.map Prod.snd ∧
      applyMethod c.program.defs l c.args = .ok 1 := by
  obtain ⟨origin,g,seen⟩ := ok
  simp only [gate,binding,Bool.and_eq_true,beq_iff_eq] at g
  obtain ⟨⟨⟨⟨⟨source,contract⟩,name⟩,tree⟩,text⟩,laws⟩ := g
  obtain ⟨src,entry,_,args,value,actual,proved⟩ := invocation_sound origin name laws seen
  exact ⟨src,entry,name,args,source,contract,tree,text,value,actual,proved⟩

end Sator.FloatSource

#print axioms Sator.FloatSource.accepted_sound
