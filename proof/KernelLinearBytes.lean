import KernelInvocation

/-! Observe the aligned word model one byte at a time. The byte order is
    the same one used for the input and output of mutable kernels. -/
namespace Sator.KernelSource.Web.Machine.Linear
open Invocation

def byteAt (m : Address.Memory) (i : Nat) : Option Nat := do
  if i ≥ heapEnd then none
  let value ← m (word (4*(i/4)))
  (encodeWord value)[i%4]?

theorem aligned {p : W} (ok : fits p) {j : Nat} (small : j < 4) :
    p.toNat + j < heapEnd ∧ word (4*((p.toNat+j)/4)) = p ∧ (p.toNat+j)%4 = j := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  refine ⟨by omega,?_,by omega⟩
  rw [show 4*((p.toNat+j)/4) = p.toNat by omega,word,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem byte_eq {m : Address.Memory} {p v : W} (ok : fits p) (read : m p = some v)
    {j : Nat} (small : j < 4) :
    byteAt m (p.toNat+j) = (encodeWord v)[j]? := by
  obtain ⟨inside,base,offset⟩ := aligned ok small
  simp [byteAt,Nat.not_le.mpr inside,base,offset,read]

def loadLE (b : Nat → Option Nat) (i : Nat) : Option W := do
  let a ← b i
  let x ← b (i+1)
  let y ← b (i+2)
  let z ← b (i+3)
  return word (a + 256*x + 65536*y + 16777216*z)

theorem load_eq {m : Address.Memory} {p v : W} (ok : fits p) (read : m p = some v) :
    loadLE (byteAt m) p.toNat = some v := by
  have byte := fun j h => byte_eq ok read (j := j) h
  unfold loadLE
  have first : byteAt m p.toNat = (encodeWord v)[0]? := byte 0 (by decide)
  rw [first,byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]
  change some (word (v.toNat%256 + 256*(v.toNat/256%256) + 65536*(v.toNat/65536%256) +
    16777216*(v.toNat/16777216%256))) = some v
  have bound : v.toNat < 4294967296 := v.isLt
  congr 1
  rw [show v.toNat%256 + 256*(v.toNat/256%256) + 65536*(v.toNat/65536%256) +
    16777216*(v.toNat/16777216%256) = v.toNat by omega,word,BitVec.ofNat_toNat,BitVec.setWidth_eq]

/-- Every byte inside the word receives the corresponding byte of the
    stored value. Even if a neighboring word is absent it stays absent. -/
theorem store_eq (m : Address.Memory) {p : W} (ok : fits p) (v : W) (i : Nat) :
    byteAt (Heap.write m p v) i =
      if p.toNat ≤ i ∧ i < p.toNat + 4 then (encodeWord v)[i-p.toNat]? else byteAt m i := by
  split
  · rename_i within
    have read : Heap.write m p v p = some v := by simp [Heap.write]
    have eq := byte_eq ok read (j := i-p.toNat) (by omega)
    rw [Nat.add_sub_of_le within.1] at eq
    exact eq
  · rename_i outside
    by_cases inside : i < heapEnd
    · have ne : word (4*(i/4)) ≠ p := by
        intro same
        have pos := congrArg BitVec.toNat same
        unfold heapEnd at inside
        rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at pos
        omega
      simp [byteAt,Heap.write,ne]
    · simp [byteAt,Nat.le_of_not_lt inside]

theorem bytes_eq {h : Store} {s : State} (rel : Rel h s) :
    byteAt s.mem = byteAt (memory h) := by
  funext i
  by_cases inside : i < heapEnd
  · have index : (word (4*(i/4))).toNat = 4*(i/4) := by
      unfold heapEnd at inside
      rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have get := rel.words (word (4*(i/4))) (by rw [index]; omega) (by rw [index]; omega)
    simp only [byteAt,get,memory]
  · simp [byteAt,Nat.le_of_not_lt inside]

theorem full_bytes {book : Array Func} {entry fuel : Nat} {args stack : List W}
    {h h' : Store} {s : State} {t : Transfers} (rel : Rel h s)
    (ok : runTraced book entry args h fuel = some ((stack,h'),t)) :
    ∃ final, runWith full book entry args s fuel = some ((stack,final),t) ∧
      final.top = cursor h' ∧ byteAt final.mem = byteAt (memory h') := by
  obtain ⟨final,exec,same,_⟩ := full_run rel ok
  exact ⟨final,exec,same.top,bytes_eq same⟩

#print axioms load_eq
#print axioms store_eq
#print axioms full_bytes

/-- Link the supplied kernel, input file, final byte projection and
    serialized results in one execution of the decoded methods. -/
theorem accepted_bytes {src name : String} {wasm input output : WasmBytes.Data} {count : Nat}
    (ok : Invocation.verify src name wasm input output = .ok count) :
    ∃ book methods id words fs entry frame stack heap events final value result,
      read src = .ok book ∧ book.length = count ∧
      book.findIdx? (·.name == name) = some id ∧ Linked book book methods ∧
      image methods name id = wasm ∧ decodeImage methods wasm = some methods ∧
      unpack input = some words ∧ encode words = input ∧ methods.mapM prepare = some fs ∧
      fs.toArray[id]? = some entry ∧ layout entry.params words = some frame ∧
      runWith full fs.toArray id frame.args (initial (Invocation.initial words)) budget =
        some ((stack,final),events) ∧
      final.top = cursor heap ∧ byteAt final.mem = byteAt (memory heap) ∧
      snapshot final = heap ∧ returned entry.result stack heap = some value ∧
      collect frame.regions words heap value = some result ∧ encode result = output := by
  obtain ⟨_,book,methods,id,srcOK,len,found,linked,img,decoded,exec⟩ := Invocation.sound ok
  obtain ⟨words,fs,entry,frame,stack,heap,value,result,unpacked,encoded,prepared,
    chosen,arranged,ran,ret,collected,out⟩ := execution exec
  have small : words.size ≤ heapStart / 4 := by
    unfold layout at arranged
    split at arranged
    · assumption
    · contradiction
  unfold run at ran
  obtain ⟨⟨pair,events⟩,traced,eq⟩ := Option.map_eq_some_iff.mp ran
  change pair = (stack,heap) at eq
  subst pair
  obtain ⟨final,ran,same,snap⟩ := full_run (initial_rel (initial_valid small)) traced
  exact ⟨book,methods,id,words,fs,entry,frame,stack,heap,events,final,value,result,
    srcOK,len,found,linked,img,decoded,unpacked,encoded,prepared,chosen,arranged,ran,
    same.top,bytes_eq same,snap,ret,collected,out⟩

#print axioms accepted_bytes
end Sator.KernelSource.Web.Machine.Linear
