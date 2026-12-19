import KernelReplay

/-! One observed invocation of an OPERA bootstrap kernel. The two files
    contain little-endian words. The original parameter types determine
    frame boundaries. No address, type tag or code comes from the frames. -/
namespace Sator.KernelSource.Web.Machine.Invocation
open WasmBytes

def encodeWord (w : W) : Data :=
  let n := w.toNat
  [n%256,n/256%256,n/65536%256,n/16777216%256]

def encode (xs : Array W) : Data := xs.toList.flatMap encodeWord

def unpack (file : Data) : Option (Array W) := do
  guard (file.length ≤ heapStart && file.length % 4 == 0)
  let mut rest := file
  let mut words := #[]
  for _ in [:file.length/4] do
    let a::b::c::d::tail := rest | none
    words := words.push (word (a + 256*b + 65536*c + 16777216*d))
    rest := tail
  guard (encode words == file)
  return words

structure Region where
  first : Nat
  count : Nat
  writable : Bool

structure Frame where
  args : List W
  regions : List Region

-- Scalar words are passed by value. Each vector consumes a distinct
-- contiguous slice, including its header even when the length is zero.
def arrange (words : Array W) : List Ty → Nat → Option Frame
  | [],i => if i = words.size then some ⟨[],[]⟩ else none
  | ty::rest,i =>
    match words[i]? with
    | none => none
    | some value =>
      if ty.scalar then
        if ty == .bit && value.toNat > 1 then none
        else (arrange words rest (i+1)).map fun f => ⟨value::f.args,f.regions⟩
      else if ty == .exclusive || ty == .shared then
        (arrange words rest (i+1+value.toNat)).map fun f =>
          ⟨word (4*i)::f.args,⟨i,value.toNat,ty == .exclusive⟩::f.regions⟩
      else none

def layout (params : List Ty) (words : Array W) : Option Frame :=
  if words.size ≤ heapStart/4 then arrange words params 0 else none

def initial (input : Array W) : Store :=
  input ++ Array.replicate (heapStart / 4 - input.size) 0

def returned (ret : Ty) (stack : List W) (h : Store) : Option (Array W) := do
  match ret,stack with
  | .unit,[] => return #[]
  | .word,[x] => return #[x]
  | .bit,[x] =>
    guard (x.toNat ≤ 1)
    return #[x]
  | .owned,[ptr] =>
    guard (ptr.toNat ≥ heapStart)
    let n ← readWord h ptr
    let first := ptr.toNat/4
    let stop := first+1+n.toNat
    guard (stop ≤ h.size && n.toNat < 1048576)
    return h.extract first stop
  | _,_ => none

def Region.stop (r : Region) := r.first+1+r.count

def Region.valid (input : Array W) (h : Store) (r : Region) : Bool :=
  r.stop ≤ h.size && r.stop ≤ input.size &&
  (h[r.first]?.map BitVec.toNat == some r.count) &&
  (r.writable || h.extract r.first r.stop == input.extract r.first r.stop)

-- Every Mut parameter must be reported, including unchanged elements.
-- Shared vectors must remain byte-identical and all lengths must agree.
def collect (regions : List Region) (input : Array W) (h : Store)
    (result : Array W) : Option (Array W) :=
  if regions.all (Region.valid input h) then
    let out := (regions.filter (·.writable)).foldl
      (fun acc r => acc ++ h.extract r.first r.stop) result
    if out.size ≤ 1048576 then some out else none
  else none

theorem effects {regions : List Region} {input h result out : Array W}
    (ok : collect regions input h result = some out) :
    out.size ≤ 1048576 ∧
    out = (regions.filter (·.writable)).foldl
      (fun acc r => acc ++ h.extract r.first r.stop) result ∧
    ∀ r ∈ regions, r.stop ≤ h.size ∧ r.stop ≤ input.size ∧
      h[r.first]?.map BitVec.toNat = some r.count ∧
      (r.writable = false → h.extract r.first r.stop = input.extract r.first r.stop) := by
  unfold collect at ok
  split at ok
  case isFalse => contradiction
  rename_i valid
  simp only at ok
  split at ok
  case isFalse => contradiction
  rename_i limit
  cases ok
  refine ⟨limit,rfl,?_⟩
  intro r member
  have good := List.all_eq_true.mp valid r member
  simp only [Region.valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.or_eq_true] at good
  obtain ⟨⟨⟨a,b⟩,n⟩,same⟩ := good
  refine ⟨a,b,n,?_⟩
  intro shared
  exact same.resolve_left (by simp [shared])

def execute (methods : List Method) (id : Nat) (file : Data) : Option Data := do
  let input ← unpack file
  let book := (← methods.mapM prepare).toArray
  let entry ← book[id]?
  let frame ← layout entry.params input
  let (stack,h) ← run book id frame.args (initial input) budget
  let result ← returned entry.result stack h
  return encode (← collect frame.regions input h result)

def verify (src name : String) (wasm input output : Data) : R Nat :=
  if src.utf8ByteSize + name.utf8ByteSize + 1 > 131072 || name == "memory" then
    .error "invalid kernel request"
  else
    match read src with
    | .error e => .error e
    | .ok book =>
      match book.findIdx? (·.name == name) with
      | none => .error "unknown entry"
      | some id =>
        match translate book book with
        | .error e => .error e
        | .ok methods =>
          if image methods name id == wasm then
            match decodeImage methods wasm with
            | none => .error "invalid kernel instructions or exceeded decode limit"
            | some decoded =>
              if decoded = methods then
                match execute decoded id input with
                | none => .error "invalid kernel frame, trap or replay limit exceeded"
                | some actual =>
                  if actual == output then .ok book.length
                  else .error "kernel result or mutable vector mismatch"
              else .error "decoded kernel instructions disagree with source"
          else .error "kernel Wasm artifact mismatch"

def Accepted (src name : String) (wasm input output : Data) (count : Nat) : Prop :=
  check src name wasm = .ok count ∧
  ∃ book methods id,
    read src = .ok book ∧ book.length = count ∧
    book.findIdx? (·.name == name) = some id ∧
    Linked book book methods ∧ image methods name id = wasm ∧
    decodeImage methods wasm = some methods ∧ execute methods id input = some output

theorem sound {src name : String} {wasm input output : Data} {count : Nat}
    (ok : verify src name wasm input output = .ok count) :
    Accepted src name wasm input output count := by
  unfold verify at ok
  split at ok
  · contradiction
  rename_i bounded
  split at ok
  · contradiction
  rename_i book source
  split at ok
  · contradiction
  rename_i id entry
  split at ok
  · contradiction
  rename_i methods translated
  split at ok
  case isFalse => contradiction
  rename_i exactBytes
  split at ok
  · contradiction
  rename_i decoded parsed
  split at ok
  case isFalse => contradiction
  rename_i same
  subst decoded
  split at ok
  · contradiction
  rename_i actual ran
  split at ok
  case isFalse => contradiction
  rename_i equal
  have n := Except.ok.inj ok
  rw [beq_iff_eq.mp equal] at ran
  refine ⟨?_,book,methods,id,source,n,entry,translate_sound translated,
    beq_iff_eq.mp exactBytes,parsed,ran⟩
  simp only [check,bounded,Bool.false_eq_true,ite_false,source,entry,translated,exactBytes,ite_true,n]

theorem execution {methods : List Method} {id : Nat} {input output : Data}
    (ok : execute methods id input = some output) :
    ∃ words fs entry frame stack heap value final,
      unpack input = some words ∧ encode words = input ∧
      methods.mapM prepare = some fs ∧ fs.toArray[id]? = some entry ∧
      layout entry.params words = some frame ∧
      run fs.toArray id frame.args (initial words) budget = some (stack,heap) ∧
      returned entry.result stack heap = some value ∧
      collect frame.regions words heap value = some final ∧ encode final = output := by
  unfold execute at ok
  obtain ⟨words,a,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨fs,b,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨entry,c,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨frame,d,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨stack,heap⟩,e,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨value,f,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨final,g,last⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨words,fs,entry,frame,stack,heap,value,final,a,?_,b,c,d,e,f,g,Option.some.inj last⟩
  unfold unpack at a
  obtain ⟨_,_,a⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨_,_,a⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨_,bound,eq⟩ := Option.bind_eq_some_iff.mp a
  cases Option.some.inj eq
  apply beq_iff_eq.mp
  unfold guard at bound
  split at bound
  · assumption
  · contradiction

/-- Replay with the cursor and aligned words of linear memory. The
    projection is taken only after the last instruction, before encoding
    the return value and every mutable region in parameter order. -/
def linearExecute (methods : List Method) (id : Nat) (file : Data) : Option Data := do
  let input ← unpack file
  let book := (← methods.mapM prepare).toArray
  let entry ← book[id]?
  let frame ← layout entry.params input
  let (stack,h) ← (Linear.traced book id frame.args (initial input) budget).map Prod.fst
  let result ← returned entry.result stack h
  return encode (← collect frame.regions input h result)

theorem initial_valid {input : Array W} (small : input.size ≤ heapStart/4) :
    Valid (initial input) := by
  simp only [Valid,initial,Array.size_append,Array.size_replicate]
  unfold heapStart heapEnd at *
  omega

theorem linear_eq (methods : List Method) (id : Nat) (file : Data) :
    linearExecute methods id file = execute methods id file := by
  unfold linearExecute execute run
  cases unpack file with
  | none => simp
  | some input =>
    by_cases small : input.size ≤ heapStart/4
    · simp only [Option.bind_eq_bind,Option.bind_some,Linear.traced_eq (initial_valid small)]
    · simp [layout,small]

theorem linear_sound {src name : String} {wasm input output : Data} {count : Nat}
    (ok : verify src name wasm input output = .ok count) :
    check src name wasm = .ok count ∧
    ∃ book methods id,
      read src = .ok book ∧ book.length = count ∧
      book.findIdx? (·.name == name) = some id ∧
      Linked book book methods ∧ image methods name id = wasm ∧
      decodeImage methods wasm = some methods ∧ linearExecute methods id input = some output := by
  simpa only [Accepted,linear_eq] using sound ok

#print axioms linear_sound

#print axioms sound
#print axioms execution
end Sator.KernelSource.Web.Machine.Invocation
