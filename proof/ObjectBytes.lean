import Containers
import Mangle

/-! A top-down serialization of the complete x86-64 leaf objects. All
    offsets are file offsets except for the three COFF relocations and
    the indexes within string tables. External tools still perform linking. -/
namespace Sator.ObjectBytes
open Core X86

abbrev Data := List Nat
def zeros (n : Nat) : Data := List.replicate n 0
def half (n : Nat) : Data := [n % 256, n / 256 % 256]
def quad (n : Nat) : Data := le n ++ le (n / 2^32)
def ascii (s : String) : Data := s.toList.map Char.toNat
def publicName (label : Data) := ascii "st_" ++ label
def typedName (label : Data) (ts : List Ty) (out : Ty) :=
  ascii "stl_" ++ (out :: ts).map (fun t => (Mangle.tag t).toNat) ++ 95 :: label

theorem public_spelling (s : String) :
    publicName (ascii s) = ascii (Interop.exported s) := by
  simp [publicName, ascii, Interop.exported, String.toList_append]

theorem typed_spelling (s : String) (ts : List Ty) (out : Ty) :
    typedName (ascii s) ts out = ascii (Mangle.alias s ts out) := by
  simp [typedName, ascii, Mangle.alias, List.map_map, Function.comp_def]
  <;> rfl

def align8 (n : Nat) := ((n+7)/8)*8

theorem align_ok (n : Nat) : n ≤ align8 n ∧ align8 n < n+8 ∧ align8 n % 8 = 0 := by
  unfold align8
  omega

def elfHeader (table : Nat) : Data :=
  [0x7f,69,76,70,2,1,1] ++ zeros 9 ++ half 1 ++ half 62 ++ le 1 ++
  zeros 16 ++ quad table ++ zeros 4 ++ half 64 ++ zeros 4 ++ half 64 ++ half 6 ++ half 4

def elfSymbol (name size : Nat) : Data :=
  le name ++ [0x12,0] ++ half 1 ++ quad 0 ++ quad size

def elfSection (name kind flags offset size link info alignment stride : Nat) : Data :=
  le name ++ le kind ++ quad flags ++ quad 0 ++ quad offset ++ quad size ++
  le link ++ le info ++ quad alignment ++ quad stride

def sectionNames : Data :=
  [0] ++ [".text", ".symtab", ".strtab", ".shstrtab", ".note.GNU-stack"].flatMap
    (fun s => ascii s ++ [0])

def elf (label : Data) (ts : List Ty) (out : Ty) (text : Data) : Data :=
  let a := publicName label
  let b := typedName label ts out
  let symbols := align8 (64 + text.length)
  let strings := symbols + 72
  let names := [0] ++ a ++ [0] ++ b ++ [0]
  let sections := strings + names.length
  let table := align8 (sections + sectionNames.length)
  let tail :=
    zeros (symbols - (64 + text.length)) ++
    zeros 24 ++ elfSymbol 1 text.length ++ elfSymbol (a.length+2) text.length ++
    names ++ sectionNames ++ zeros (table - (sections + sectionNames.length)) ++
    zeros 64 ++
    elfSection 1 1 6 64 text.length 0 0 16 0 ++
    elfSection 7 2 0 symbols 72 3 1 8 24 ++
    elfSection 15 3 0 strings names.length 0 0 1 0 ++
    elfSection 23 3 0 sections sectionNames.length 0 0 1 0 ++
    elfSection 33 1 0 table 0 0 0 1 0
  elfHeader table ++ (text ++ tail)

def shortName (name : Data) := name ++ zeros (8 - name.length)
def coffName (name : Data) (atString : Nat) :=
  if name.length ≤ 8 then shortName name else le 0 ++ le atString
def longName (name : Data) : Data := if name.length ≤ 8 then [] else name ++ [0]

def coffSection (name : String) (n pos relocations count flags : Nat) : Data :=
  shortName (ascii name) ++ zeros 8 ++ le n ++ le pos ++ le relocations ++
  le 0 ++ half count ++ half 0 ++ le flags

def coffHeader (size : Nat) : Data :=
  let xdata := 140 + size
  let pdata := xdata + 8
  let rel := pdata + 12
  half 0x8664 ++ half 3 ++ le 0 ++ le (rel+30) ++ le 3 ++ zeros 4 ++
  coffSection ".text" size 140 0 0 0x60500020 ++
  coffSection ".xdata" 8 xdata 0 0 0x40300040 ++
  coffSection ".pdata" 12 pdata rel 3 0x40300040

def relocation (offset symbol : Nat) : Data :=
  le offset ++ le symbol ++ half 3

def coffSymbol (name : Data) (sectionId kind storage : Nat) : Data :=
  name ++ le 0 ++ half sectionId ++ half kind ++ [storage,0]

def coff (label : Data) (ts : List Ty) (out : Ty) (text unwind : Data) : Data :=
  let a := publicName label
  let b := typedName label ts out
  let strings := longName a ++ longName b
  let tail :=
    le 0 ++ le text.length ++ le 0 ++
    relocation 0 0 ++ relocation 4 0 ++ relocation 8 1 ++
    coffSymbol (coffName a 4) 1 0x20 2 ++
    coffSymbol (shortName (ascii ".xdata")) 2 0 3 ++
    coffSymbol (coffName b (4+(longName a).length)) 1 0x20 2 ++
    le (4+strings.length) ++ strings
  coffHeader text.length ++ (text ++ (unwind ++ tail))

theorem fixed_elf (n : Nat) : (elfHeader n).length = 64 := by rfl

theorem fixed_coff (n : Nat) : (coffHeader n).length = 140 := by rfl

theorem name_size (name : Data) (k : Nat) : (coffName name k).length = 8 := by
  unfold coffName
  split
  · simp [shortName,zeros]
    omega
  · rfl

theorem long_name_offset (name : Data) (k : Nat) (long : 8 < name.length) (bound : k < 2^32) :
    read ((coffName name k).drop 4) = k ∧ longName name = name ++ [0] := by
  have h : ¬ name.length ≤ 8 := by omega
  have ok : read (le k) = k := by simpa using read_le k [] bound
  rw [coffName, ite_eq_right h, longName, ite_eq_right h]
  exact ⟨ok,rfl⟩

/-- Extracting a verified slice never assumes that an arbitrary malformed
    object is well laid out. The subsequent theorems require exact files. -/
def slice (file : Data) (offset size : Nat) := (file.drop offset).take size

theorem extract (p code suffix : Data) {n : Nat} (h : p.length = n) :
    slice (p ++ (code ++ suffix)) n code.length = code := by
  subst n
  simp [slice]

theorem elf_text (label : Data) (ts : List Ty) (out : Ty) (text : Data) :
    slice (elf label ts out text) 64 text.length = text := by
  unfold elf
  exact extract _ _ _ (fixed_elf _)

theorem coff_text (label : Data) (ts : List Ty) (out : Ty) (text unwind : Data) :
    slice (coff label ts out text unwind) 140 text.length = text := by
  unfold coff
  exact extract _ _ _ (fixed_coff _)

theorem coff_unwind (label : Data) (ts : List Ty) (out : Ty) (text unwind : Data)
    (h : unwind.length = 8) :
    slice (coff label ts out text unwind) (140 + text.length) 8 = unwind := by
  unfold coff
  dsimp only
  rw [← List.append_assoc, ← h]
  apply extract
  rw [List.length_append, fixed_coff]

#print axioms public_spelling
#print axioms typed_spelling
#print axioms align_ok
#print axioms fixed_elf
#print axioms fixed_coff
#print axioms name_size
#print axioms long_name_offset
#print axioms elf_text
#print axioms coff_text
#print axioms coff_unwind
end Sator.ObjectBytes
