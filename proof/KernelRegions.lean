import KernelInvocation
import KernelStore

/-! Recover bounds from success of the typed argument decoder. Header
    and data are disjoint from every later argument and from the heap. -/
namespace Sator.KernelSource.Web.Machine.Invocation

def Separated (input : Array W) (i : Nat) (regions : List Region) : Prop :=
  i ≤ input.size ∧
  (∀ r ∈ regions, i ≤ r.first ∧ r.stop ≤ input.size ∧
    input[r.first]?.map BitVec.toNat = some r.count) ∧
  regions.Pairwise (fun a b => a.stop ≤ b.first)

theorem separated {input : Array W} {params : List Ty} {i : Nat} {frame : Frame}
    (ok : arrange input params i = some frame) :
    Separated input i frame.regions := by
  induction params generalizing i frame with
  | nil =>
    rw [arrange] at ok
    split at ok
    · rename_i endpos
      cases ok
      simp [Separated,endpos]
    · contradiction
  | cons ty rest ih =>
    rw [arrange] at ok
    split at ok
    · contradiction
    rename_i value found
    split at ok
    · split at ok
      · contradiction
      obtain ⟨next,recur,eq⟩ := Option.map_eq_some_iff.mp ok
      subst frame
      obtain ⟨bound,inside,pairs⟩ := ih recur
      refine ⟨by omega,?_,pairs⟩
      intro r member
      obtain ⟨later,tail⟩ := inside r member
      exact ⟨by omega,tail⟩
    · split at ok
      case isFalse => contradiction
      obtain ⟨next,recur,eq⟩ := Option.map_eq_some_iff.mp ok
      subst frame
      obtain ⟨bound,inside,pairs⟩ := ih recur
      refine ⟨by omega,?_,List.pairwise_cons.mpr ⟨?_,pairs⟩⟩
      · intro r member
        rcases List.mem_cons.mp member with head|tail
        · subst r
          exact ⟨Nat.le_refl i,bound,by simp [found]⟩
        · obtain ⟨later,more⟩ := inside r tail
          exact ⟨by omega,more⟩
      · exact fun b hb => (inside b hb).1

theorem isolated {input : Array W} {params : List Ty} {frame : Frame}
    (ok : layout params input = some frame) :
    Valid (initial input) ∧ (cursor (initial input)).toNat = heapStart ∧
    frame.regions.Pairwise (fun a b => a.stop ≤ b.first) ∧
    ∀ r ∈ frame.regions, 4*r.stop ≤ heapStart ∧
      ∃ n, readWord (initial input) (word (4*r.first)) = some n ∧ n.toNat = r.count := by
  unfold layout at ok
  split at ok
  case isFalse => contradiction
  rename_i small
  obtain ⟨_,inside,pairs⟩ := separated ok
  have size : (initial input).size = heapStart/4 := by
    rw [initial,Array.size_append,Array.size_replicate]
    omega
  have valid : Valid (initial input) := by
    rw [Valid,size]
    decide
  refine ⟨valid,by rw [cursor_eq valid,size]; rfl,pairs,?_⟩
  intro r member
  obtain ⟨_,bound,read⟩ := inside r member
  obtain ⟨v,pos,eq⟩ := Option.map_eq_some_iff.mp read
  have first : r.first < input.size := (Array.getElem?_eq_some_iff.mp pos).choose
  have pointer : (word (4*r.first)).toNat = 4*r.first := by
    unfold heapStart at small
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega,v,?_,eq⟩
  rw [readWord,pointer,ite_eq_left (show (4*r.first%4 == 0) = true from beq_iff_eq.mpr (by omega)),show 4*r.first/4 = r.first by omega,
      initial,Array.getElem?_append_left first,pos]

#print axioms isolated
end Sator.KernelSource.Web.Machine.Invocation
