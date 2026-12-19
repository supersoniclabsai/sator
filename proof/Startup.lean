import ImageBytes

/-! Canonical command-line and output stubs. Branches to the error path
    are assembled from the size of the remaining argument blocks. Calls
    to Windows imports use an offset from the end of the instruction. -/
namespace Sator.Startup
open Core ObjectBytes X86 ImageBytes

def frame (win : Bool) (slots : Nat) : Nat :=
  align (max 64 (4*slots)) 16 + if win then 8 else 0

def call (iat slot next : Nat) : Data :=
  [0xff,0x15] ++ le (iat + 8*slot - next)

def winEntry (iat : Nat) : Data :=
  [0x48,0x83,0xec,40] ++ call iat 0 10 ++
  [0x48,0x83,0xc4,40,0x48,0x89,0xc6,0x31,0xc9,
    0x0f,0xb7,0x16,0x85,0xd2,0x0f,0x84] ++ le 33 ++
  [0x83,0xfa,34,0x0f,0x85] ++ le 3 ++
  [0x83,0xf1,1,0x48,0x83,0xc6,2,0x85,0xc9,0x0f,0x85] ++ le (2^32-35) ++
  [0x83,0xfa,32,0x0f,0x87] ++ le (2^32-44)

def space : Data :=
  [0x0f,0xb7,0x16,0x85,0xd2,0x0f,0x84] ++ le 18 ++
  [0x83,0xfa,32,0x0f,0x87] ++ le 9 ++
  [0x48,0x83,0xc6,2,0xe9] ++ le (2^32-29)

def argSize (win : Bool) (t : Ty) : Nat :=
  (if win then 110 else 79) + match t with | .word => 0 | .bit => 9

/-- The error target lies exactly far bytes after this argument block. -/
def argument (win : Bool) (i : Nat) (t : Ty) (far : Nat) : Data :=
  let source := if win then space ++ [0x48,0x89,0xf7] else [0x48,0x8b,0x3e,0x48,0x83,0xc6,8]
  let readDigit := [0x0f,if win then 0xb7 else 0xb6,0x17,0x83,0xea,48,0x83,0xfa,9]
  let store := X86.encode (.store i)
  let checkBit := match t with
    | .word => []
    | .bit => [0x83,0xf8,1,0x0f,0x87] ++ le (far+7)
  let stop := if win then [0x48,0x89,0xfe,0x83,0xfa,32,0x0f,0x87] else [0x0f,0x85]
  let ending := [0x83,0xc2,48] ++ stop ++ le (far+checkBit.length+7) ++ checkBit ++ store
  let next := [0x48,0x83,0xc7,if win then 2 else 1] ++ readDigit ++
    [0x0f,0x86] ++ le (2^32-39)
  let digit := [0x48,0x6b,0xc0,10,0x48,0x01,0xd0,0x48,0x89,0xc1,0x48,0xc1,0xe9,32,
    0x0f,0x85] ++ le (far+ending.length+19) ++ next
  source ++ [0x31,0xc0] ++ readDigit ++ [0x0f,0x87] ++ le (far+ending.length+39) ++ digit ++ ending

def argBytes (win : Bool) : List Ty → Nat
  | [] => if win then 37 else 0
  | t :: ts => argSize win t + argBytes win ts

def arguments (win : Bool) (far : Nat) : Nat → List Ty → Data
  | _, [] => if win then space ++ [0x85,0xd2,0x0f,0x85] ++ le far else []
  | i, t :: ts =>
    argument win i t (far+argBytes win ts) ++ arguments win far (i+1) ts

def inputSize (win : Bool) (ts : List Ty) := (if win then 70 else 27) + argBytes win ts

def beginInput (win : Bool) (ts : List Ty) (slots size : Nat) : Data :=
  let far := size + (if win then 110 else 67)
  let alloc := [0x48,0x81,0xec] ++ le (frame win slots)
  if win then
      winEntry (pages (inputSize true ts + size + 123) + 80) ++ alloc
  else
      [0x48,0x89,0xe6] ++ alloc ++ [0x48,0x81,0x3e] ++ le (ts.length+1) ++
        [0x0f,0x85] ++ le (far+argBytes false ts+4) ++ [0x48,0x83,0xc6,16]

def setup (win : Bool) (ts : List Ty) (slots size : Nat) : Data :=
  beginInput win ts slots size ++ arguments win (size + if win then 110 else 67) 0 ts

def decimal : Data :=
  [0x48,0x8d,0x74,0x24,63,0xc6,6,10,0xbf] ++ le 1 ++ [0xb9] ++ le 10 ++
  [0x31,0xd2,0xf7,0xf1,0x80,0xc2,48,0x48,0xff,0xce,0x88,0x16,
    0xff,0xc7,0x85,0xc0,0x0f,0x85] ++ le (2^32-22)

def linuxFinish : Data :=
  [0x89,0xfa,0xbf] ++ le 1 ++ [0xb8] ++ le 1 ++
  [0x0f,5,0x31,0xff,0x39,0xd0,0x40,0x0f,0x95,0xc7,0xe9] ++ le 5 ++
  [0xbf] ++ le 2 ++ [0xb8] ++ le 60 ++ [0x0f,5,0x0f,0x0b]

def winFinish (pc : Nat) : Data :=
  let iat := pages (pc+83) + 80
  [0xb9] ++ le (2^32-11) ++ call iat 1 (pc+11) ++
  [0x48,0x89,0xc1,0x48,0x89,0xf2,0x41,0x89,0xf8,0x4c,0x8d,0x4c,0x24,40,
    0x48,0xc7,0x44,0x24,32] ++ le 0 ++ call iat 2 (pc+40) ++
  [0xb9] ++ le 1 ++ [0x85,0xc0,0x0f,0x84] ++ le 22 ++
  [0x39,0x7c,0x24,40,0x0f,0x85] ++ le 12 ++
  [0x31,0xc9,0xe9] ++ le 5 ++ [0xb9] ++ le 2 ++ call iat 3 (pc+81) ++ [0x0f,0x0b]

def finish (win : Bool) (bytes : Nat) :=
  decimal ++ if win then winFinish (bytes+40) else linuxFinish

def program (win : Bool) (ts : List Ty) (slots : Nat) (code : Data) : Data :=
  setup win ts slots code.length ++ (code ++ finish win (inputSize win ts + code.length))

def file (win : Bool) (ts : List Ty) (slots : Nat) (code : Data) : Data :=
  executable win (program win ts slots code)

theorem frame_ok (win : Bool) (slots : Nat) (h : slots ≤ 1008) :
    64 ≤ frame win slots ∧ 4*slots ≤ frame win slots ∧ frame win slots < 4096 ∧
    frame win slots % 16 = (if win then 8 else 0) := by
  cases win <;> simp [frame,align] <;> omega

theorem arg_size (win : Bool) (i : Nat) (t : Ty) (far : Nat) :
    (argument win i t far).length = argSize win t := by
  cases win <;> cases t <;> rfl

theorem arg_sum (win : Bool) (far i : Nat) (ts : List Ty) :
    (arguments win far i ts).length = argBytes win ts := by
  induction ts generalizing i with
  | nil => cases win <;> rfl
  | cons t ts ih => rw [arguments,List.length_append,arg_size,ih,argBytes]

theorem arg_bound (win : Bool) (ts : List Ty) :
    argBytes win ts ≤ 37 + 119 * ts.length := by
  induction ts with
  | nil => cases win <;> decide
  | cons t ts ih =>
    have bound : argSize win t ≤ 119 := by cases win <;> cases t <;> decide
    rw [argBytes,List.length_cons]
    omega

theorem setup_size (win : Bool) (ts : List Ty) (slots n : Nat) :
    (setup win ts slots n).length = inputSize win ts := by
  unfold setup
  rw [List.length_append,arg_sum]
  cases win <;> rfl

theorem output_size (win : Bool) (n : Nat) :
    (finish win n).length = (if win then 123 else 81) := by
  cases win <;> simp only [finish, Bool.false_eq_true, ↓reduceIte, List.length_append,
    winFinish, linuxFinish, decimal, call, width32, List.length_cons, List.length_nil] <;> rfl

theorem total_size (win : Bool) (ts : List Ty) (slots : Nat) (code : Data) :
    (program win ts slots code).length = inputSize win ts + code.length +
      (if win then 123 else 81) := by
  rw [program,List.length_append,List.length_append,setup_size,output_size,Nat.add_assoc]

def rows (win : Bool) (far : Nat) : Nat → List Ty → List Data
  | i, [] => [arguments win far i []]
  | i, t :: ts =>
    argument win i t (far+argBytes win ts) :: rows win far (i+1) ts

theorem rows_ok (win : Bool) (far i : Nat) (ts : List Ty) :
    (rows win far i ts).flatten = arguments win far i ts := by
  induction ts generalizing i with
  | nil => simp [rows]
  | cons t ts ih => rw [rows,List.flatten_cons,ih,arguments]

def chunks (win : Bool) (ts : List Ty) (slots : Nat) (code : Data) : List Data :=
  let n := inputSize win ts + code.length + if win then 123 else 81
  let far := code.length + if win then 110 else 67
  header win n :: beginInput win ts slots code.length ::
    (rows win far 0 ts ++ [code, finish win (inputSize win ts + code.length),trailer win n])

theorem join {win : Bool} {ts : List Ty} {slots : Nat} {code : Data} {parts : List Data}
    (same : chunks win ts slots code = parts) :
    file win ts slots code = parts.flatten := by
  subst parts
  rw [file,executable,total_size]
  simp only [program,setup,chunks,List.flatten_cons,List.flatten_append,rows_ok,
    List.flatten_nil,List.append_nil,List.append_assoc]

theorem fits (win : Bool) (ts : List Ty) (slots : Nat) (code : Data)
    (arity : ts.length ≤ 127) (cap : code.length < 2^30) :
    (program win ts slots code).length + 8192 < 2^31 := by
  rw [total_size,inputSize]
  have limit := arg_bound win ts
  split <;> omega

theorem payload (win : Bool) (ts : List Ty) (slots : Nat) (code : Data) :
    slice (file win ts slots code) (start win + inputSize win ts) code.length = code := by
  unfold file program
  rw [← setup_size win ts slots code.length]
  exact extract_body _ _ _ _

theorem rest (win : Bool) (ts : List Ty) (slots : Nat) (code : Data) :
    (file win ts slots code).drop (start win + inputSize win ts) =
      code ++ (finish win (inputSize win ts + code.length) ++
        trailer win (program win ts slots code).length) := by
  let n := (program win ts slots code).length
  let p := header win n ++ setup win ts slots code.length
  have h : p.length = start win + inputSize win ts := by
    unfold p
    rw [List.length_append,header_size,setup_size]
  unfold file executable
  change (header win n ++ ((setup win ts slots code.length ++ (code ++
    finish win (inputSize win ts + code.length))) ++ trailer win n)).drop _ = _
  rw [List.append_assoc (setup _ _ _ _), List.append_assoc code, ← List.append_assoc, ← h]
  exact List.drop_left

/-- The last RIP-relative call can see its exact import, even if the
    program ends precisely at a page boundary. -/
theorem call_lands {n slot next : Nat} (fit : n + 8192 < 2^31)
    (k : slot < 4) (within : next ≤ n) :
    let iat := pages n + 80
    let word := X86.read ((call iat slot next).drop 2)
    word < 2^31 ∧ 4096 + next + word = importsRva n + 80 + 8*slot := by
  have low := (disjoint n).1
  have high : pages n < n + 4096 := (Image.align_pow2 n 4096 (by decide)).2
  unfold importsRva at *
  have value : X86.read (le (pages n + 80 + 8*slot - next)) =
      pages n + 80 + 8*slot - next := by
    simpa using read_le (pages n + 80 + 8*slot - next) [] (by omega)
  change X86.read (le (pages n + 80 + 8*slot - next)) < 2^31 ∧
    4096 + next + X86.read (le (pages n + 80 + 8*slot - next)) =
      4096 + pages n + 80 + 8*slot
  rw [value]
  omega

#print axioms frame_ok
#print axioms arg_size
#print axioms arg_sum
#print axioms arg_bound
#print axioms setup_size
#print axioms output_size
#print axioms total_size
#print axioms rows_ok
#print axioms join
#print axioms fits
#print axioms payload
#print axioms rest
#print axioms call_lands
end Sator.Startup
