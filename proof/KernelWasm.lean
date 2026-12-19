import KernelSource
import WasmBytes

/-! Canonical translation of a complete OPERA bootstrap module. The two
    runtime routines precede all source functions in the index space. -/
namespace Sator.KernelSource.Web
open WasmBytes

def bytes : Inst → Data
  | .const n => encode (.const (BitVec.ofNat 32 n))
  | .get i => encode (.get i)
  | .set i => encode (.set i)
  | .call i => 0x10 :: uint (i+2)
  | .alu op => encode (.alu op)
  | .div => [0x6e] | .rem => [0x70] | .shl => [0x74] | .shr => [0x76] | .eqz => [0x45]
  | .load => [0x28,2,0] | .store => [0x36,2,0]
  | .address => [0x10,0] | .alloc => [0x10,1]
  | .cond value => [4,if value then 0x7f else 0x40]
  | .otherwise => [5] | .finish => [11]
  | .loopStart => [2,0x40,3,0x40]
  | .exitIf => [0x0d,1] | .repeatLoop => [0x0c,0,11,11]
  | .drop => [0x1a] | .ret => [0x0f]

def bodyBytes (n : Nat) (instructions : Data) :=
  sizePrefix (locals n ++ instructions ++ [11])

def trapIf : Data := [4,0x40,0,11]
def heapStart := 2097152
def heapEnd := 33554432

/-- Trap on unsigned index >= length, then skip the length word. -/
def checkedAddress : Data := bodyBytes 0 (
  [Inst.get 1,.get 0,.load,.alu .ge].flatMap bytes ++ trapIf ++
  [Inst.get 0,.get 1,.const 1,.alu .add,.const 4,.alu .mul,.alu .add].flatMap bytes)

/-- Save old heap cursor, check available words, store length and bump cursor.
    Nonzero fills count down, calling the same checked address routine. -/
def allocate : Data := bodyBytes 1 (
  [Inst.get 0,.const heapEnd].flatMap bytes ++ [0x23,0,0x22,2] ++
  [Inst.alu .sub,.const 2,.shr,.alu .ge].flatMap bytes ++ trapIf ++
  [Inst.get 2,.get 0,.store,.get 2,.get 0,.const 1,.alu .add,.const 4,.alu .mul,
    .alu .add].flatMap bytes ++ [0x24,0] ++
  [Inst.get 1,.cond false,.loopStart,.get 0,.eqz,.exitIf,.get 2,.get 0,.const 1,
    .alu .sub].flatMap bytes ++ [0x22,0] ++
  [Inst.address,.get 1,.store,.repeatLoop,.finish,.get 2].flatMap bytes)

def methodBytes (m : Method) : Data :=
  let guards := m.params.zipIdx.flatMap fun (t,i) => if t == .bit then guardBytes i else []
  bodyBytes m.locals (guards ++ m.code.flatMap bytes ++ if m.result == .unit then [] else [0])

def sig (n : Nat) (result : Bool) : Data :=
  0x60 :: (uint n ++ List.replicate n 0x7f ++ if result then [1,0x7f] else [0])

def image (methods : List Method) (entry : String) (id : Nat) : Data :=
  let count := methods.length + 2
  let types := sig 2 true ++ sig 2 true ++
    methods.flatMap (fun m => sig m.params.length (m.result != .unit))
  let names := [2] ++ sizePrefix ("memory".toList.map Char.toNat) ++ [2,0] ++
    sizePrefix (entry.toList.map Char.toNat) ++ [0] ++ uint (id+2)
  header ++ segment 1 (uint count ++ types) ++
    segment 3 (uint count ++ (List.range count).flatMap uint) ++
    segment 5 ([1,1] ++ uint 512 ++ uint 512) ++
    segment 6 ([1,0x7f,1] ++ bytes (.const heapStart) ++ [11]) ++
    segment 7 names ++ segment 10 (uint count ++ checkedAddress ++ allocate ++
      methods.flatMap methodBytes)

def translate (book : List Decl) : List Decl → R (List Method)
  | [] => .ok []
  | d::ds =>
    match lower book d with
    | .error e => .error e
    | .ok m =>
      match translate book ds with
      | .error e => .error e
      | .ok ms => .ok (m::ms)

def check (src entry : String) (file : Data) : R Nat :=
  if src.utf8ByteSize + entry.utf8ByteSize + 1 > 131072 || entry == "memory" then
    .error "invalid kernel request"
  else
    match read src with
    | .error e => .error e
    | .ok book =>
      match book.findIdx? (·.name == entry) with
      | none => .error "unknown entry"
      | some id =>
        match translate book book with
        | .error e => .error e
        | .ok methods =>
          if image methods entry id == file then .ok book.length
          else .error "kernel Wasm artifact mismatch"

inductive Linked (book : List Decl) : List Decl → List Method → Prop
  | nil : Linked book [] []
  | cons {d m ds ms} : lower book d = .ok m → Linked book ds ms → Linked book (d::ds) (m::ms)

theorem translate_sound {book ds : List Decl} {ms : List Method}
    (ok : translate book ds = .ok ms) : Linked book ds ms := by
  induction ds generalizing ms with
  | nil =>
    simp [translate] at ok
    subst ms
    exact .nil
  | cons d ds ih =>
    cases h : lower book d with
    | error e => simp [translate,h] at ok
    | ok m =>
      cases t : translate book ds with
      | error e => simp [translate,h,t] at ok
      | ok rest =>
        simp [translate,h,t] at ok
        subst ms
        exact .cons h (ih t)

theorem check_sound {src entry : String} {file : Data} {count : Nat}
    (ok : check src entry file = .ok count) :
    ∃ book methods id, read src = .ok book ∧ book.length = count ∧
      book.findIdx? (·.name == entry) = some id ∧
      Linked book book methods ∧ image methods entry id = file := by
  unfold check at ok
  split at ok
  · contradiction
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
  · rename_i eq
    exact ⟨book,methods,id,hr,Except.ok.inj ok,hi,translate_sound ht,beq_iff_eq.mp eq⟩
  · contradiction

/-- Arithmetic side conditions of the two runtime routines. The heap
    invariant and the argument ABI must be supplied by the caller. -/
theorem allocation_fits {ptr n : Nat} (lo : heapStart ≤ ptr) (hi : ptr ≤ heapEnd)
    (guarded : n < (heapEnd - ptr) / 4) :
    heapStart ≤ ptr ∧ ptr < ptr + 4*(n+1) ∧ ptr + 4*(n+1) ≤ heapEnd ∧
    ptr + 4*(n+1) < 2^32 := by
  unfold heapEnd at *
  omega

theorem access_fits {ptr n i : Nat} (fits : ptr + 4*(n+1) ≤ heapEnd) (inside : i < n) :
    ptr + 4 ≤ ptr + 4*(i+1) ∧ ptr + 4*(i+1) + 4 ≤ ptr + 4*(n+1) ∧
    ptr + 4*(i+1) < 2^32 := by
  unfold heapEnd at *
  omega

end Sator.KernelSource.Web
