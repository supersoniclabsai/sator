import KernelRegions

/-! Element-level properties for the argument and result frames.
    Check addressing against the actual bytes of the Wasm runtime helper,
    and locate every final mutable word past the return value. -/
namespace Sator.KernelSource.Web.Machine.Invocation

theorem input_cell {input : Array W} {params : List Ty} {frame : Frame} {r : Region}
    (ok : layout params input = some frame) (member : r ∈ frame.regions) (i : W) :
    let p := word (4*r.first)
    let h := initial input
    addressOf h p i = Address.run checkedAddress (memory h) p i ∧
    (i.toNat ≥ r.count → addressOf h p i = none) ∧
    (i.toNat < r.count → ∃ a v, addressOf h p i = some a ∧
      a.toNat = 4*(r.first+1+i.toNat) ∧ readWord h a = some v ∧
      input[r.first+1+i.toNat]? = some v) := by
  obtain ⟨valid,_,_,bounds⟩ := isolated ok
  obtain ⟨endpos,n,header,count⟩ := bounds r member
  have same := address_rep valid (memory_rep _) header i
  have len := read_rep valid (memory_rep _) header
  refine ⟨same,?_,?_⟩
  · intro outside
    rw [same]
    exact Address.trap _ _ _ _ len (by omega)
  · intro inside
    have atStart : (word (4*r.first)).toNat = 4*r.first := by
      unfold heapStart Region.stop at endpos
      rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have fits : (word (4*r.first)).toNat + 4*(n.toNat+1) ≤ heapEnd := by
      unfold heapEnd
      unfold heapStart Region.stop at endpos
      omega
    obtain ⟨a,addr,pos,_,_⟩ := Address.access _ _ _ _ len fits (by omega : i.toNat < n.toNat)
    unfold layout at ok
    split at ok
    case isFalse => contradiction
    have bound := ((separated ok).2.1 r member).2.1
    unfold Region.stop at bound
    have index : r.first+1+i.toNat < input.size := by omega
    refine ⟨a,input[r.first+1+i.toNat],same.trans addr,by omega,?_,Array.getElem?_eq_getElem index⟩
    rw [readWord,ite_eq_left (beq_iff_eq.mpr (show a.toNat%4 = 0 by omega)),
        show a.toNat/4 = r.first+1+i.toNat by omega,
        initial,Array.getElem?_append_left index,Array.getElem?_eq_getElem index]

def appendRegion (h acc : Array W) (r : Region) := acc ++ h.extract r.first r.stop

private theorem keep {h acc : Array W} (rest : List Region) {i : Nat} (bound : i < acc.size) :
    (rest.foldl (appendRegion h) acc)[i]? = acc[i]? := by
  induction rest generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons,ih (by rw [appendRegion,Array.size_append]; omega),
        appendRegion,Array.getElem?_append_left bound]

/-- Offset zero is the header. Offsets one through count give the elements.
    The offset in the output is computed from the return value and only
    those mutable vectors preceding this particular parameter. -/
theorem output_cell {input h result out : Array W} {before after : List Region} {r : Region}
    (ok : collect (before ++ r::after) input h result = some out)
    (writable : r.writable = true) {i : Nat} (inside : i ≤ r.count) :
    let base := ((before.filter (·.writable)).foldl (appendRegion h) result).size
    ∃ v, h[r.first+i]? = some v ∧ out[base+i]? = some v := by
  obtain ⟨_,eq,all⟩ := effects ok
  have bound := (all r (by simp)).1
  unfold Region.stop at bound
  have idx : r.first+i < h.size := by omega
  refine ⟨h[r.first+i],Array.getElem?_eq_getElem idx,?_⟩
  change out = (_ : List Region).foldl (appendRegion h) result at eq
  rw [eq,List.filter_append,List.filter_cons_of_pos writable,List.foldl_append,List.foldl_cons]
  rw [keep _ (by rw [appendRegion,Array.size_append,Array.size_extract,Region.stop]; omega)]
  rw [appendRegion,Array.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      Array.getElem?_extract,ite_eq_left (by unfold Region.stop; omega),Array.getElem?_eq_getElem idx]

theorem shared_cell {input h result out : Array W} {regions : List Region} {r : Region}
    (ok : collect regions input h result = some out) (member : r ∈ regions)
    (shared : r.writable = false) {i : Nat} (inside : i ≤ r.count) :
    ∃ v, h[r.first+i]? = some v ∧ input[r.first+i]? = some v := by
  obtain ⟨a,b,_,unchanged⟩ := (effects ok).2.2 r member
  have eq := congrArg (fun xs : Array W => xs[i]?) (unchanged shared)
  unfold Region.stop at a b
  simp only [Array.getElem?_extract,Region.stop] at eq
  rw [ite_eq_left (by omega),ite_eq_left (by omega)] at eq
  exact ⟨_,eq.trans (Array.getElem?_eq_getElem (by omega)),Array.getElem?_eq_getElem (by omega)⟩

#print axioms input_cell
#print axioms output_cell
#print axioms shared_cell
end Sator.KernelSource.Web.Machine.Invocation
