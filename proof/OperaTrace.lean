import OperaRebuild

/-! The compiler cannot submit a trace. The reviewer captures vector
    transfers during the decoded execution, then compares every word
    with its own reconstruction of the requested compilation. -/
namespace Sator.OperaPipeline.Trace
open KernelSource KernelSource.Web KernelSource.Web.Machine WasmBytes
open KernelSource.Web.Machine.Compilation

abbrev Stage := String × Data × Data

def resolve (ds : List Decl) : List Stage → Transfers
  | [] => some []
  | (name,input,out)::rest => do
    let id ← ds.findIdx? (·.name == name)
    return (id,false,input) :: (id,true,out) :: (← resolve ds rest)

/-- The second entry of a portable compiler shares the first entry's
    fixed-point check. This function by itself does not check the seed. -/
def observe (compiler : String) (seed : Data) (src name : String) (wasm : Data)
    (stages : List Stage) : R Unit :=
  if src.utf8ByteSize + name.utf8ByteSize + 1 ≤ 131072 && name != "memory" then
    match KernelSource.read compiler with
    | .error e => .error e
    | .ok ds =>
      match ds.findIdx? (·.name == "compile"),translate ds ds with
      | some id,.ok expected =>
        match decodeImage expected seed,resolve ds stages with
        | some methods,some wanted =>
          match invokeWithTransfers methods id (request src name) budget with
          | some (bytes,some actual) =>
            if bytes.all (· < 256) && bytes == wasm then
              if actual == wanted then .ok ()
              else .error "unified stage input, MIR or return mismatch"
            else .error "unified compiler produced a different Wasm or target artifact"
          | _ => .error "invalid unified invocation or transfer limit exceeded"
        | _,_ => .error "unresolved unified stage or invalid compiler image"
      | _,_ => .error "missing compiler method or invalid translation"
  else .error "invalid unified compiler request"

/-- Fail closed on missing, extra or unreadable transfers. In particular
    two failed observations are never considered a match. -/
def inspect (compiler : String) (seed : Data) (src name : String) (wasm : Data)
    (stages : List Stage) : R Unit :=
  match replay compiler seed with
  | .error e => .error ("compiler replay failed: " ++ e)
  | .ok _ => observe compiler seed src name wasm stages

def Observed (compiler : String) (seed : Data) (src name : String) (wasm : Data)
    (stages : List Stage) : Prop :=
  ∃ ds methods id events, KernelSource.read compiler = .ok ds ∧
    ds.findIdx? (·.name == "compile") = some id ∧ Linked ds ds methods ∧
    image methods "compile" id = seed ∧ decodeImage methods seed = some methods ∧
    invoke methods id (request compiler "compile") budget = some seed ∧
    resolve ds stages = some events ∧
    invokeWithTransfers methods id (request src name) budget = some (wasm,some events)

theorem sound {compiler src name : String} {seed wasm : Data} {stages : List Stage}
    (ok : inspect compiler seed src name wasm stages = .ok ()) :
    Generates compiler seed src name wasm ∧ Observed compiler seed src name wasm stages := by
  unfold inspect at ok
  split at ok
  · contradiction
  rename_i count fixed
  unfold observe at ok
  obtain ⟨_,ds,methods,id,source,_,found,linked,canonical,decoded,self⟩ := replay_sound fixed
  have translated : translate ds ds = .ok methods := by
    suffices ∀ decls ms, Linked ds decls ms → translate ds decls = .ok ms from this _ _ linked
    intro decls ms h
    induction h with
    | nil => rfl
    | cons head _ ih => simp [translate,head,ih]
  split at ok
  case isFalse => contradiction
  simp only [source,found,translated,decoded] at ok
  split at ok
  all_goals try contradiction
  rename_i sameMethods resolved
  cases Option.some.inj sameMethods
  split at ok
  all_goals try contradiction
  rename_i bytes actual ran
  split at ok
  case isFalse => contradiction
  rename_i exactBytes
  split at ok
  case isFalse => contradiction
  rename_i exactEvents
  obtain ⟨bounded,same⟩ := Bool.and_eq_true_iff.mp exactBytes
  cases beq_iff_eq.mp same
  cases beq_iff_eq.mp exactEvents
  refine ⟨⟨ds,methods,id,source,found,linked,canonical,decoded,self,?_⟩,
          ⟨ds,methods,id,_,source,found,linked,canonical,decoded,self,resolved,ran⟩⟩
  rw [invoke,invokeWords,ran]
  change (guard (wasm.all (· < 256) = true) : Option Unit).bind (fun _ => some wasm) = some wasm
  rw [bounded]
  rfl

/-- The same modeled word addresses and runtime helpers produce both
    the compiler fixed point and each observed stage's complete vector. -/
theorem Observed.linear {compiler src name : String} {seed wasm : Data} {stages : List Stage}
    (ok : Observed compiler seed src name wasm stages) :
    ∃ ds methods id events, KernelSource.read compiler = .ok ds ∧
      ds.findIdx? (·.name == "compile") = some id ∧ Linked ds ds methods ∧
      image methods "compile" id = seed ∧ decodeImage methods seed = some methods ∧
      Linear.emit methods id (request compiler "compile") budget = some seed ∧
      resolve ds stages = some events ∧
      Linear.transfers methods id (request src name) budget = some (wasm,some events) := by
  simpa only [Observed,Linear.emit_eq,Linear.transfers_eq] using ok

#print axioms Observed.linear

def scalarPlan (src entry : String) (mir wasm : Data) : List Stage :=
  [("lower_linked", request src entry,mir),("scalar_wasm",mir,wasm)]

def scalar (compiler : String) (seed : Data) (src entry : String) (contracts : List String)
    (wasm : Data) : R Unit :=
  match VerifySource.read [src] contracts with
  | .error e => .error e
  | .ok book =>
    match book.defs.find? (·.name == entry) with
    | none => .error "missing scalar entry"
    | some root =>
      match wire root with
      | none => .error "unrepresentable scalar MIR"
      | some mir => inspect compiler seed src ("scalar:" ++ entry) wasm (scalarPlan src entry mir wasm)

theorem scalar_sound {compiler src entry : String} {seed wasm : Data} {contracts : List String}
    (ok : scalar compiler seed src entry contracts wasm = .ok ()) :
    Generates compiler seed src ("scalar:" ++ entry) wasm ∧
    ∃ book root mir, VerifySource.read [src] contracts = .ok book ∧
      book.defs.find? (·.name == entry) = some root ∧ wire root = some mir ∧
      Observed compiler seed src ("scalar:" ++ entry) wasm (scalarPlan src entry mir wasm) := by
  unfold scalar at ok
  split at ok
  · contradiction
  rename_i book source
  split at ok
  · contradiction
  rename_i root chosen
  split at ok
  · contradiction
  rename_i mir encoded
  exact ⟨(sound ok).1,book,root,mir,source,chosen,encoded,(sound ok).2⟩

#print axioms sound
#print axioms scalar_sound

/-- A rebuilt scalar writer runs on the very MIR returned by lower_linked
    and supplied to scalar_wasm inside the unified compiler. -/
theorem scalar_writer {compiler reader writer src entry : String} {seed wasm : Data}
    {contracts : List String} {bytes : List UInt8}
    (trace : scalar compiler seed src entry contracts wasm = .ok ())
    (back : rebuild compiler seed writer "compile" = .ok ())
    (output : build reader (some writer) src entry contracts = .ok bytes) :
    Compilation.Generates compiler seed src ("scalar:" ++ entry) wasm ∧
    ∃ book root mir, VerifySource.read [src] contracts = .ok book ∧
      book.defs.find? (·.name == entry) = some root ∧ wire root = some mir ∧
      Observed compiler seed src ("scalar:" ++ entry) wasm (scalarPlan src entry mir wasm) ∧
      Ran reader "lower_linked" (request src entry) mir ∧
      Reproduced compiler seed writer "compile" mir (bytes.map UInt8.toNat) := by
  obtain ⟨gen,book,root,mir,source,found,wired,seen⟩ := scalar_sound trace
  have link : linked reader writer src entry contracts = .ok (bytes.map UInt8.toNat) := build_sound output
  obtain ⟨other,m,data,read,chosen,lowered,encoded,written⟩ := linked_sound link
  have eq : other = book := Except.ok.inj (read.symm.trans source)
  subst other
  have sel : m = root := Option.some.inj (chosen.symm.trans found)
  subst m
  have same : data = mir := Option.some.inj (encoded.symm.trans wired)
  subst data
  refine ⟨gen,book,root,mir,source,found,wired,seen,lowered,?_⟩
  simp only [scalar,source,found,wired] at trace
  unfold inspect at trace
  split at trace
  · contradiction
  rename_i n fixed
  exact reproduced fixed back written

#print axioms scalar_writer
end Sator.OperaPipeline.Trace
