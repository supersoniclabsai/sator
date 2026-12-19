import TensorSource
import WasmBytes

/-! A second Wasm encoder accepts only a checked dense schedule.
    Each destination has a single producer. Code length is independent
    of the number of iterations in the matrix and reduction loops. -/
namespace Sator.TensorWasm
open TensorMemory Tensor WasmBytes

def constant (n : Nat) : Data := 0x41 :: sint (BitVec.ofNat 32 n)
def getLocal (i : Nat) : Data := [0x20,i]
def setLocal (i : Nat) : Data := [0x21,i]

/-- Parameter 0 carries the input byte count. Locals 1, 2 and 3 are
    row, column and reduction indices. The other six hold words. -/
def counted (localId first last increment : Nat) (inner : Data) : Data :=
  if first ≥ last then [] else
  constant first ++ setLocal localId ++ [0x03,0x40] ++ inner ++
  getLocal localId ++ constant increment ++ [0x6a,0x22,localId] ++ constant last ++
  [0x49,0x0d,0,0x0b]

def align (wide : Bool) : Nat := if wide then 3 else 2

def linear (s : Shape) (row col : Nat) : Data :=
  if s.rows = 1 then (if s.cols = 1 then constant 0 else getLocal col)
  else if s.cols = 1 then getLocal row
  else getLocal row ++ constant s.cols ++ [0x6c] ++ getLocal col ++ [0x6a]

def addressOf (w : Bool) (b : Block) (row col : Nat) : Data :=
  linear b.dims row col ++ constant (align w) ++ [0x74]

def offset (b : Block) (d : Nat) := b.base + axis b.dims.cols d

def access (w store : Bool) (b : Block) (d : Nat) : Data :=
  let op := if store then (if w then 0x39 else 0x38) else (if w then 0x2b else 0x2a)
  [op,align w] ++ uint (width w * offset b d)

def load (w : Bool) (b : Block) (row col : Nat) (d : Nat := 0) :=
  addressOf w b row col ++ access w false b d

def zero (w : Bool) : Data :=
  (if w then 0x44 else 0x43) :: List.replicate (width w) 0

def canonical (w : Bool) : Data :=
  if w then [0x44,0,0,0,0,0,0,0xf8,0x7f] else [0x43,0,0,0xc0,0x7f]

def binary (w : Bool) : Binary → Data
  | .add => [if w then 0xa0 else 0x92]
  | .sub => [if w then 0xa1 else 0x93]
  | .mul => [if w then 0xa2 else 0x94]

def relu (w : Bool) : Data :=
  setLocal 4 ++ zero w ++ getLocal 4 ++ getLocal 4 ++ zero w ++
  [if w then 0x65 else 0x5f,0x1b]

def normalize (w : Bool) : Data :=
  setLocal 4 ++ getLocal 4 ++ canonical w ++ getLocal 4 ++ getLocal 4 ++
  [if w then 0x61 else 0x5b,0x1b]

def store (w final : Bool) (b : Block) (d : Nat) (value : Data) : Data :=
  addressOf w b 1 2 ++ value ++ (if final then normalize w else []) ++ access w true b d

def summed (w final : Bool) (dst a : Block) (rows : Bool) : Data :=
  let source := if rows then load w a 3 2 else load w a 1 3
  let length := if rows then a.dims.rows else a.dims.cols
  zero w ++ setLocal 6 ++ counted 3 0 length 1
    (getLocal 6 ++ source ++ binary w .add ++ setLocal 6) ++
    store w final dst 0 (getLocal 6)

def stripe (w final : Bool) (dst a b : Block) (bias : Option Block)
    (activate : Bool) (n : Nat) : Data :=
  let lanes := List.range n
  let init := lanes.flatMap fun d => zero w ++ setLocal (6+d)
  let update := lanes.flatMap fun d =>
    getLocal (6+d) ++ getLocal 5 ++ load w b 3 2 d ++
    binary w .mul ++ binary w .add ++ setLocal (6+d)
  let results := lanes.flatMap fun d =>
    let add := bias.elim [] (fun z => load w z 1 2 d ++ binary w .add)
    store w final dst d (getLocal (6+d) ++ add ++ (if activate then relu w else []))
  init ++ counted 3 0 a.dims.cols 1 (load w a 1 3 ++ setLocal 5 ++ update) ++ results

def stage (w final : Bool) (g : Step) : Data :=
  let dst := g.dst
  let n := dst.dims.cols
  let all := counted 2 0 n 1
  let one := fun (value : Data) => all (store w final dst 0 value)
  counted 1 0 dst.dims.rows 1 <| match g.op with
    | .copy x => one (load w x 1 2)
    | .trans x => one (load w x 2 1)
    | .relu x => one (load w x 1 2 ++ relu w)
    | .rows x => all (summed w final dst x true)
    | .cols x => all (summed w final dst x false)
    | .zip k x y => one (load w x 1 2 ++ load w y 1 2 ++ binary w k)
    | .gemm a b c act =>
      counted 2 0 (bulk n) 4 (stripe w final dst a b c act 4) ++
      counted 2 (bulk n) n 1 (stripe w final dst a b c act 1)

def functionBody (p : Plan) : Data :=
  let w := p.wide
  let out := p.output
  [2,3,0x7f,6,if w then 0x7c else 0x7d] ++
    getLocal 0 ++ constant (width w * cells p.inputs) ++ [0x47,0x04,0x40,0,0x0b] ++
    (p.steps.flatMap fun g => stage w (decide (g.dst = out)) g) ++
    constant (width w * out.base) ++ [0x0b]

def fields (p : Plan) : List (String × Nat) :=
  let w := width p.wide
  let z := p.output
  [("input_count",p.inputs.length),("input_bytes",w * cells p.inputs),
   ("output_offset",w * z.base),("output_bytes",w * z.dims.area),
   ("element_bytes",w),("output_rows",z.dims.rows),("output_cols",z.dims.cols)] ++
   p.inputs.zipIdx.flatMap fun (b,i) =>
     let label := "input" ++ toString i
     [(label ++ "_offset",w*b.base),(label ++ "_rows",b.dims.rows),(label ++ "_cols",b.dims.cols)]

def globals (fs : List (String × Nat)) : Data :=
  uint fs.length ++ fs.flatMap (fun f => [0x7f,0] ++ constant f.2 ++ [0x0b])

def symbol (name : String) (kind index : Nat) : Data :=
  sizePrefix (name.toList.map Char.toNat) ++ [kind] ++ uint index

def exports (name : String) (fs : List (String × Nat)) : Data :=
  uint (fs.length + 3) ++ symbol "memory" 2 0 ++ symbol "run" 0 0 ++
  symbol ("st_tensor_" ++ name) 0 0 ++
  fs.zipIdx.flatMap (fun (f,i) => symbol f.1 3 i)

def memory (p : Plan) : Data := [1,1] ++ uint p.pages ++ uint p.pages

def image (name : String) (p : Plan) : Data :=
  let fs := fields p
  header ++ (segment 1 (signature 1) ++ (segment 3 functions ++
    (segment 5 (memory p) ++ (segment 6 (globals fs) ++
      (segment 7 (exports name fs) ++ segment 10 (codeData (functionBody p)))))))

def accept (sources : List String) (entry : String) (actual : Data) : Bool :=
  match TensorSource.read sources entry with
  | .error _ => false
  | .ok p => check p && (actual == image entry p)

theorem accepted {sources : List String} {entry : String} {actual : Data}
    (h : accept sources entry actual) :
    ∃ p, TensorSource.read sources entry = .ok p ∧ Certified p ∧ actual = image entry p := by
  unfold accept at h
  split at h
  · contradiction
  · rename_i p ok
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨p,ok,sound h.1,h.2⟩

theorem unique {sources : List String} {entry : String} {x y : Data}
    (a : accept sources entry x) (b : accept sources entry y) : x = y := by
  obtain ⟨p,s,_,rfl⟩ := accepted a
  obtain ⟨q,t,_,rfl⟩ := accepted b
  rw [s] at t
  cases t
  rfl

theorem reject_suffix {src entry data} (accepted : accept src entry data)
    {more : Data} (trailing : more ≠ []) : ¬ accept src entry (data ++ more) := by
  intro pass
  have length := congrArg List.length (unique accepted pass)
  simp only [List.length_append] at length
  have : more.length = 0 := by omega
  exact trailing (List.length_eq_zero_iff.mp this)

theorem same_page_limits {p : Plan} (cert : Certified p) (rest : Data) :
    readU (uint p.pages ++ (uint p.pages ++ rest)) =
      some (p.pages, uint p.pages ++ rest) ∧
    readU (uint p.pages ++ rest) = some (p.pages, rest) := by
  have fits : p.pages < 2^32 := by have := cert.pages.2; omega
  exact ⟨uint_inverse _ _ fits, uint_inverse _ _ fits⟩

theorem body_framing (p : Plan) (tail : Data) (fit : (codeData (functionBody p)).length < 2^32) :
    readSegment 10 (segment 10 (codeData (functionBody p)) ++ tail) =
      some (codeData (functionBody p), tail) := segment_inverse 10 _ _ fit

/-- An offset immediate accounts for the lane. Singleton columns
    address the same input for all lanes of a broadcast. -/
theorem stripe_index (s : Shape) (i j d : Nat) :
    broadcastIndex s i j + axis s.cols d = broadcastIndex s i (j+d) := by
  by_cases h : s.cols = 1 <;> simp [broadcastIndex, Shape.index, axis, h, Nat.add_assoc]

theorem lane_access {p : Plan} (cert : Certified p) {b : Block}
    (range : b.stop ≤ p.capacity) {i j d : Nat}
    (live : broadcastIndex b.dims i (j+d) < b.dims.area) :
    let w := width p.wide
    let x := w * offset b d + w * broadcastIndex b.dims i j
    x + w ≤ p.pages * 65536 ∧ x + w ≤ 2^32 := by
  have addr := (address cert range live).2
  rw [← stripe_index] at addr
  simp only [offset, Nat.mul_add] at addr ⊢
  omega

end Sator.TensorWasm

#print axioms Sator.TensorWasm.accepted
#print axioms Sator.TensorWasm.unique
#print axioms Sator.TensorWasm.reject_suffix
#print axioms Sator.TensorWasm.same_page_limits
#print axioms Sator.TensorWasm.body_framing
#print axioms Sator.TensorWasm.lane_access
