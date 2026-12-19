import FloatVerdict
import WasmBytes

/-! Rebuild the complete Wasm file from the independently parsed kernel.
    Use the scalar encoder's LEB128, lengths, guards and module header.
    This establishes byte identity, not the semantics of a Wasm engine. -/
namespace Sator.FloatSource.Web
open WasmBytes

def tag (w : Nat) : Nat := if w == 64 then 0x7c else 0x7f

def load (i : Nat) : Data := 0x20 :: uint i
def save (i : Nat) : Data := 0x21 :: uint i

def constant (n : Nat) : Data :=
  0x44 :: (List.range 8).map (fun i => (n / 256^i) % 256)

def normalize (i : Nat) :=
  save i ++ load i ++ constant 0x7ff8000000000000 ++ load i ++ load i ++ [0x61,0x1b]

def opcode (w : Nat) (op : String) : Option Nat :=
  if w == 64 then
    match op with
    | "+" => some 0xa0 | "-" => some 0xa1 | "*" => some 0xa2 | "/" => some 0xa3
    | "==" => some 0x61 | "!=" => some 0x62 | "<" => some 0x63 | ">" => some 0x64
    | "<=" => some 0x65 | ">=" => some 0x66 | _ => none
  else
    match op with
    | "/" => some 0x6e | "%" => some 0x70
    | "<<" => some 0x74 | ">>" => some 0x76
    | _ => (VerifySource.kernelBin op).map (fun p => Wasm.opcode p.1)

def builtinCode (base w out : Nat) (op : String) : Option Data := do
  match op with
  | "F64" | "double" => return if w == out then [] else [0xb8]
  | "U32" | "word" => return if w == out then [] else [0xfc,3]
  | "abs" => return [0x99]
  | "sqrt" => return [0x9f]
  | "bits_lo" => return normalize base ++ [0xbd,0xa7]
  | "bits_hi" => return normalize base ++ [0xbd,0x42,32,0x88,0xa7]
  | "min" | "max" =>
    let i := if w == 64 then base else base+2
    let xy := load i ++ load (i+1)
    let cmp ← opcode w (if op == "min" then "<=" else ">=")
    let nan := if w == 64 then load (i+1) ++ load (i+1) ++ [0x62,0x72] else []
    return save (i+1) ++ save i ++ xy ++ xy ++ [cmp] ++ nan ++ [0x1b]
  | _ => none

def choice (w : Nat) (test yes no : Data) :=
  test ++ [4,tag w] ++ yes ++ [5] ++ no ++ [11]

def expr (base : Nat) (env : Env) : Term → Option Data
  | .lit 64 n => some (constant n)
  | .lit _ n => some (0x41 :: sint (BitVec.ofNat 32 n))
  | .var _ key => (env.lookup key).map load
  | .unary w _ e => do
    let x ← expr base env e
    if w == 32 then return [0x41,0] ++ x ++ [0x6b]
    return x ++ [if w == 0 then 0x45 else 0x9a]
  | .binary w op a b => do
    let x ← expr base env a
    let y ← expr base env b
    if op == "&&" then return choice w x y [0x41,0]
    if op == "||" then return choice w x [0x41,1] y
    return x ++ y ++ [← opcode a.ty op]
  | .apply w op args => do
    let xs ← (args.map (expr base env)).mapM id
    match op, xs with
    | "select", [c,x,y] => return choice w c x y
    | "as_double", [x,y] => return x ++ [0xad] ++ y ++ [0xad,0x42,32,0x86,0x84,0xbf]
    | _, _ =>
      let first ← args.head?
      return xs.flatten ++ (← builtinCode base first.ty w op)
  | .call _ i args => do
    let xs ← (args.map (expr base env)).mapM id
    return xs.flatten ++ [0x10] ++ uint i

def localsOf : Tree → Data
  | .ret _ => []
  | .bind _ e t => tag e.ty :: localsOf t
  | .branch _ y n => localsOf y ++ localsOf n

def block (base out : Nat) : Tree → Env → Nat → Option Data
  | .ret e, env, _ => do
    return (← expr base env e) ++ (if out == 64 then normalize base else [])
  | .bind name e t, env, i => do
    return (← expr base env e) ++ save i ++ (← block base out t ((name,i)::env) (i+1))
  | .branch c y n, env, i => do
    return choice out (← expr base env c) (← block base out y env i)
      (← block base out n env (i + (localsOf y).length))

def function (f : Function) : Option Data := do
  let params := f.decl.args.zipIdx
  let base := params.length
  let ts := [0x7c,0x7c,0x7f,0x7f] ++ localsOf f.body
  guard (base + ts.length ≤ 50000)
  let guards := params.flatMap fun ((_,w),i) => if w == 0 then guardBytes i else []
  let env := params.map (fun ((key,_),i) => (key,i))
  let body ← block base f.decl.ret f.body env (base+4)
  return sizePrefix (uint ts.length ++ ts.flatMap (fun t => [1,t]) ++ guards ++ body ++ [11])

def signatureOf (f : Function) :=
  let args := f.decl.args.map (fun p => tag p.2)
  [0x60] ++ sizePrefix args ++ [1,tag f.decl.ret]

def image (p : Program) (name : String) (i : Nat) : Option Data := do
  let n := p.defs.length
  let bodies ← p.defs.mapM function
  let label := name.toUTF8.data.toList.map UInt8.toNat
  return header ++ segment 1 (uint n ++ p.defs.flatMap signatureOf) ++
    segment 3 (uint n ++ (List.range n).flatMap uint) ++
    segment 7 ([1] ++ sizePrefix label ++ [0] ++ uint i) ++ segment 10 (uint n ++ bodies.flatten)

def checkBytes (c : Candidate) (file : Data) : Bool :=
  image c.program c.entry.decl.name c.id == some file

theorem accepted_wasm_sound {runtime : String} {r : Request} {d : Bundle} {c : Candidate}
    {out : String} {file : Data} (ok : Accepted runtime r d c out) (h : checkBytes c file) :
    read r.sources r.contracts = .ok c.program ∧
    d.tree = schedule r.name c.program ∧
    image c.program r.name c.id = some file ∧
    applyMethod c.program.defs c.entry c.args = .ok c.value ∧
    (parseValue c.entry.decl.ret out).map (observable c.entry.decl.ret) =
      some (observable c.entry.decl.ret c.value) := by
  obtain ⟨src,_,name,_,_,_,tree,_,value,seen,_⟩ := accepted_sound ok
  unfold checkBytes at h
  rw [name] at h
  exact ⟨src,tree,beq_iff_eq.mp h,value,seen⟩

/-- Standalone review. The only submitted artifact is the original
    Wasm binary. The entry point and observations are reviewer inputs. -/
def Direct (r : Request) (c : Candidate) (out : String) (file : Data) : Prop :=
  derive r = .ok c ∧ c.entry.decl.name = r.name ∧
  c.program.laws.all (holds c.program c.entry c.args) ∧
  matchesValue c out ∧ checkBytes c file

theorem direct_sound {r : Request} {c : Candidate} {out : String} {file : Data}
    (ok : Direct r c out file) :
    read r.sources r.contracts = .ok c.program ∧
    c.program.defs[c.id]? = some c.entry ∧ c.entry.decl.name = r.name ∧
    arguments c.entry r.inputs = some c.args ∧
    image c.program r.name c.id = some file ∧
    applyMethod c.program.defs c.entry c.args = .ok c.value ∧
    (parseValue c.entry.decl.ret out).map (observable c.entry.decl.ret) =
      some (observable c.entry.decl.ret c.value) ∧
    ∀ l ∈ c.program.laws, l.decl.args.map Prod.snd = c.entry.decl.args.map Prod.snd ∧
      applyMethod c.program.defs l c.args = .ok 1 := by
  obtain ⟨origin,name,laws,seen,bytes⟩ := ok
  obtain ⟨src,entry,_,args,value,actual,proved⟩ := invocation_sound origin name laws seen
  unfold checkBytes at bytes
  rw [name] at bytes
  exact ⟨src,entry,name,args,beq_iff_eq.mp bytes,value,actual,proved⟩

end Sator.FloatSource.Web

#print axioms Sator.FloatSource.Web.direct_sound

#print axioms Sator.FloatSource.Web.accepted_wasm_sound
