import FloatLaw

/-! A closed recognition rule. Neither a claimed result nor a
    caller-provided function index is accepted as evidence. -/
namespace Sator.FloatSource.ExactLaw
open Binary64 Machine.Primitive

def isPair (op actual expected : String) : Term → Bool
  | .binary 0 "==" (.apply 32 left [.var 64 x]) (.apply 32 right [.var 64 y]) =>
    left == op && right == op && x == actual && y == expected
  | _ => false

theorem pair_ok {op a b : String} {t : Term} (h : isPair op a b t) : t = pair op a b := by
  unfold isPair at h
  split at h
  · simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := h
    rfl
  contradiction

def gate (id : Nat) (op : Op) (clause : Function) : Bool :=
  match clause.decl.args,clause.body with
  | [(a,64),(b,64)],
    .bind expected expr (.bind actual (.call 64 i [.var 64 x,.var 64 y])
      (.ret (.binary 0 "&&" lo hi))) =>
    a != b && expected != a && expected != b && actual != expected &&
    i == id && x == a && y == b && isPair "bits_lo" actual expected lo &&
    isPair "bits_hi" actual expected hi && decide (op ∈ arithmeticCandidates a b expr)
  | _,_ => false

theorem gate_sound {budget : Nat} {fs : List Function} {f clause : Function} {id : Nat} {op : Op}
    (root : fs[id]? = some f) (source : Realizes f op budget) (room : budget ≤ 50000) (h : gate id op clause)
    (x y : Bits) : applyMethod fs clause [x.toNat,y.toNat] = .ok 1 := by
  unfold gate at h
  split at h
  · rename_i a b expected expr actual i u v lo hi params tree
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ne,ea⟩,eb⟩,distinct⟩,idx⟩,hu⟩,hv⟩,low⟩,high⟩,member⟩ := h
    rw [arithmetic_sound member,idx,hu,hv,pair_ok low,pair_ok high] at tree
    exact law_run root source room a b expected actual params tree ne ea eb distinct x y
  contradiction

/-- Reject each empty or comment-only contract file, even when other
    files supply laws. The combined reader enforces unique names. -/
def hasLaw (text : String) : Bool :=
  match VerifySource.tokenize text true with
  | .error _ => false
  | .ok ts => ts.contains "law"

def certify (src entry : String) (contracts : List String) (wasm : WasmBytes.Data) : Option Nat := do
  let .ok book := read [src] contracts | none
  let id := book.defs.findIdx (·.decl.name == entry)
  let f ← book.defs[id]?
  guard (f.decl.name == entry && decide (book.laws.length > 0) && contracts.all hasLaw)
  guard (checkWith (fun op => sourceGate op f && book.laws.all (gate id op)) [src] entry wasm)
  return book.laws.length

def Certified (src entry : String) (contracts : List String) (wasm : WasmBytes.Data) (count : Nat) : Prop :=
  ∃ book id f op, read [src] contracts = .ok book ∧ book.defs[(id : Nat)]? = some f ∧
    f.decl.name = entry ∧ f.decl.ret = 64 ∧
    book.laws.length = count ∧ count > 0 ∧
    ∀ x y : Bits,
      let args := [x.toNat,y.toNat]
      let z := eval op x y
      applyMethod book.defs f args = .ok z.toNat ∧
      Machine.runModule wasm entry args = some (.double (observe z)) ∧
      ∀ clause ∈ book.laws, holds book f args clause ∧ applyMethod book.defs clause args = .ok 1

theorem certify_sound {src entry : String} {contracts : List String} {wasm : WasmBytes.Data} {count : Nat}
    (ok : certify src entry contracts wasm = some count) :
    Certified src entry contracts wasm count := by
  unfold certify at ok
  split at ok
  all_goals try contradiction
  rename_i book parsed
  cases root : book.defs[book.defs.findIdx (·.decl.name == entry)]? with
  | none => simp [root] at ok
  | some f =>
    simp only [root,Option.bind_eq_bind,Option.bind_some,guard,Option.pure_def] at ok
    split at ok
    all_goals try contradiction
    rename_i valid
    split at ok
    all_goals try contradiction
    rename_i checked
    obtain ⟨_,_,_,op,matched,_,_,_,_,_,_,runs⟩ := sound_with checked
    obtain ⟨srcGate,allLaws⟩ := Bool.and_eq_true_iff.mp matched
    obtain ⟨ret,a,b,params,ne,tree⟩ := source_sound srcGate
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
    cases ok
    refine ⟨book,_,f,op,parsed,root,valid.1.1,ret,rfl,valid.1.2,?_⟩
    intro x y
    refine ⟨source_run _ _ _ _ _ params tree ne x y,(runs x y).2,?_⟩
    intro l mem
    have checked := List.all_eq_true.mp allLaws l mem
    have ran := gate_sound root (realizes_gate srcGate) (by decide) checked x y
    refine ⟨?_,ran⟩
    unfold gate at checked
    split at checked
    · rename_i lawParams _
      simp [holds,params,lawParams,ran]; rfl
    contradiction

#print axioms certify_sound
end Sator.FloatSource.ExactLaw
