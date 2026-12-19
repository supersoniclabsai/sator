import ObjectBytes
import Image

/-! Fixed x86-64 executable formats. The code enters at the beginning of
    the text segment. Windows addresses within the import table are RVAs. -/
namespace Sator.ImageBytes
open X86 ObjectBytes

def align (n a : Nat) := ((n+a-1)/a)*a
def pages (n : Nat) := align n 4096
def sectors (n : Nat) := align n 512
def importsRva (n : Nat) := 4096 + pages n

def elfHeader (n : Nat) : Data :=
  let size := 176+n
  [0x7f,69,76,70,2,1,1] ++ zeros 9 ++ half 3 ++ half 62 ++ le 1 ++ quad 176 ++
  quad 64 ++ zeros 12 ++ half 64 ++ half 56 ++ half 2 ++ zeros 6 ++
  le 1 ++ le 5 ++ zeros 24 ++ quad size ++ quad size ++ quad 4096 ++
  le 0x6474e551 ++ le 6 ++ zeros 40 ++ quad 16

def peSection (s : String) (size rva extent offset flags : Nat) : Data :=
  shortName (ascii s) ++ le size ++ le rva ++ le extent ++ le offset ++ zeros 12 ++ le flags

def peHeader (n : Nat) : Data :=
  let raw := sectors n
  let rva := importsRva n
  let dos := [77,90] ++ zeros 58 ++ le 128 ++ zeros 64
  let machine := [80,69,0,0] ++ half 0x8664 ++ half 2 ++ zeros 12 ++ half 240 ++ half 0x22
  let image := half 0x20b ++ [1,0] ++ le raw ++ le 512 ++ le 0 ++ le 4096 ++ le 4096 ++
    quad 0x140000000 ++ le 4096 ++ le 512 ++ half 6 ++ zeros 6 ++ half 6 ++ zeros 6 ++
    le (rva+4096) ++ le 512 ++ le 0 ++ half 3 ++ half 0x160 ++
    quad 8388608 ++ quad 4096 ++ quad 1048576 ++ quad 4096 ++ le 0 ++ le 16
  let directories := zeros 8 ++ le rva ++ le 40 ++ zeros 24 ++ le (rva+256) ++
    le 12 ++ zeros 48 ++ le (rva+80) ++ le 40 ++ zeros 24
  dos ++ machine ++ image ++ directories ++
  peSection ".text" n 4096 raw 512 0x60000020 ++
  peSection ".idata" 512 rva 512 (512+raw) 0xc0000040 ++ zeros 40

def thunks (rva : Nat) :=
  quad (rva+136) ++ quad (rva+154) ++ quad (rva+170) ++ quad (rva+182) ++ quad 0

-- Hint fields, terminators and alignment are included in these bytes.
def importNames : Data :=
  [107,101,114,110,101,108,51,50,46,100,108,108,0,0,0,0, -- kernel32.dll
   0,0,71,101,116,67,111,109,109,97,110,100,76,105,110,101,87,0, -- GetCommandLineW
   0,0,71,101,116,83,116,100,72,97,110,100,108,101,0,0, -- GetStdHandle
   0,0,87,114,105,116,101,70,105,108,101,0, -- WriteFile
   0,0,69,120,105,116,80,114,111,99,101,115,115,0] -- ExitProcess

def imports (n : Nat) : Data :=
  let rva := importsRva n
  let table := thunks rva
  le (rva+40) ++ zeros 8 ++ le (rva+120) ++ le (rva+80) ++ zeros 20 ++ table ++ table ++
  importNames ++ zeros 60 ++ le 4096 ++ le 12 ++ zeros 248

def start (win : Bool) := if win then 512 else 176

def header (win : Bool) (n : Nat) :=
  if win then peHeader n else elfHeader n

def trailer (win : Bool) (n : Nat) :=
  if win then zeros (sectors n - n) ++ imports n else []

def executable (win : Bool) (code : Data) : Data :=
  header win code.length ++ (code ++ trailer win code.length)

theorem width16 (n : Nat) : (half n).length = 2 := by rfl
theorem width32 (n : Nat) : (le n).length = 4 := by rfl
theorem width64 (n : Nat) : (quad n).length = 8 := by rfl
theorem padding (n : Nat) : (zeros n).length = n := List.length_replicate

theorem header_size (win : Bool) (n : Nat) : (header win n).length = start win := by
  cases win <;> simp only [header, start, Bool.false_eq_true, ↓reduceIte,
    elfHeader, peHeader, peSection, List.length_append, padding, width16, width32, width64]
    <;> rfl

theorem names_size : importNames.length = 76 := by rfl

theorem import_size (n : Nat) : (imports n).length = 512 := by
  simp only [imports, thunks, List.length_append, padding, width32, width64, names_size]

theorem disjoint (n : Nat) :
    4096+n ≤ importsRva n ∧ importsRva n % 4096 = 0 ∧
    512+n ≤ 512+sectors n ∧ (512+sectors n) % 512 = 0 := by
  unfold importsRva pages sectors align
  omega

theorem executable_size (win : Bool) (code : Data) :
    (executable win code).length =
      if win then 1024 + sectors code.length else 176 + code.length := by
  have bounds := disjoint code.length
  unfold executable
  rw [List.length_append,List.length_append,header_size]
  cases win <;> simp [start,trailer,zeros,import_size] <;> omega

theorem import_bytes (code : Data) :
    (executable true code).drop (512 + sectors code.length) = imports code.length := by
  have bounds := disjoint code.length
  change (header true code.length ++ (code ++
    (zeros (sectors code.length - code.length) ++ imports code.length))).drop _ = _
  rw [← List.append_assoc,← List.append_assoc]
  rw [← show (header true code.length ++ code ++ zeros (sectors code.length - code.length)).length =
        512 + sectors code.length by
          simp [header_size,start,zeros]
          omega, List.drop_left]

theorem extract_body (win : Bool) (before code after : Data) :
    slice (executable win (before ++ (code ++ after))) (start win + before.length)
      code.length = code := by
  unfold executable
  rw [List.append_assoc before, List.append_assoc code, ← List.append_assoc]
  apply extract
  rw [List.length_append,header_size]

/-- The mapped executable segment is read-only. The Windows import section
    is outside this segment even after rounding to a page boundary. -/
def text (win : Bool) (n : Nat) : Image.Segment :=
  ⟨start win, if win then 4096 else 176, n, false, true⟩

theorem mapped (win : Bool) (code : Data) (bounded : code.length < 2^31) :
    Image.imageValid (text win code.length) (executable win code).length := by
  have bounds := disjoint code.length
  rw [executable_size]
  cases win <;> simp [Image.imageValid,text,start] <;> omega

#print axioms header_size
#print axioms import_size
#print axioms disjoint
#print axioms executable_size
#print axioms import_bytes
#print axioms extract_body
#print axioms mapped
end Sator.ImageBytes
