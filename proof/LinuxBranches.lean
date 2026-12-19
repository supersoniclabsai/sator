import OperaLinux

/-! Check the actual near-branch encodings in the Linux input stub.
    Offsets below are relative to the beginning of the current block. -/
namespace Sator.OperaLinux
open Core Startup

def Jump (stream : List Nat) (atByte condition target : Nat) : Prop :=
  ∃ displacement : Nat, (stream.drop atByte).take 6 = [15,condition] ++ X86.le displacement ∧
    displacement < 2^31 ∧ atByte + 6 + displacement = target

def Block (t : Ty) (stream : List Nat) (error : Nat) : Prop :=
  Jump stream 18 0x87 error ∧ Jump stream 38 0x85 error ∧
  (stream.drop 57).take 6 = [15,0x86] ++ X86.le (2^32 - 39) ∧
  Jump stream 66 0x85 error ∧ (t = .bit → Jump stream 75 0x87 error)

theorem block (t : Ty) (i far : Nat) (suffix : List Nat) (bound : far < 2^30) :
    Block t (argument false i t far ++ suffix) (argSize false t + far) := by
  cases t with
  | word =>
    change Block _ _ (79 + far)
    exact ⟨⟨far+55,rfl,by omega,by omega⟩,⟨far+35,rfl,by omega,by omega⟩,rfl,
      ⟨far+7,rfl,by omega,by omega⟩,by intro h; contradiction⟩
  | bit =>
    change Block _ _ (88 + far)
    exact ⟨⟨far+64,rfl,by omega,by omega⟩,⟨far+44,rfl,by omega,by omega⟩,rfl,
      ⟨far+16,rfl,by omega,by omega⟩,fun _ => ⟨far+7,rfl,by omega,by omega⟩⟩

def Blocks : List Ty → List Nat → Nat → Prop
  | [], _, _ => True
  | t::ts, stream, error =>
    Block t stream error ∧ Blocks ts (stream.drop (argSize false t)) (error - argSize false t)

theorem blocks (ts : List Ty) (i far : Nat) (suffix : List Nat)
    (bound : argBytes false ts + far < 2^30) :
    Blocks ts (arguments false far i ts ++ suffix) (argBytes false ts + far) := by
  induction ts generalizing i with
  | nil => trivial
  | cons t ts ih =>
    rw [argBytes] at bound
    rw [Blocks,arguments,List.append_assoc,argBytes]
    constructor
    · rw [show argSize false t + argBytes false ts + far =
        argSize false t + (far + argBytes false ts) by omega]
      exact block _ _ _ _ (by omega)
    · rw [show argSize false t + argBytes false ts + far - argSize false t =
        argBytes false ts + far by omega]
      rw [← arg_size false i t (far + argBytes false ts),List.drop_left]
      exact ih _ (by omega)

/-- All input failures land at MOV EDI,2 followed by SYS_exit(60).
    The digit loop branches from next PC 63 back to byte 24. -/
def ErrorPaths (ts : List Ty) (file : List Nat) : Prop :=
  file.drop (file.length - 14) = [0xbf,2,0,0,0,0xb8,60,0,0,0,15,5,15,11] ∧
  Jump (file.drop 176) 17 0x85 (file.length - 14 - 176) ∧
  Blocks ts (file.drop 203) (file.length - 14 - 203)

theorem paths (ts : List Ty) (slots : Nat) (code : List Nat)
    (bound : argBytes false ts + code.length + 94 < 2^30) :
    ErrorPaths ts (file false ts slots code) := by
  let pre := beginInput false ts slots code.length
  let args := arguments false (code.length + 67) 0 ts
  let ending := finish false (inputSize false ts + code.length)
  let head := ImageBytes.header false (program false ts slots code).length
  have h : head.length = 176 := ImageBytes.header_size _ _
  have p : pre.length = 27 := rfl
  have a : args.length = argBytes false ts := arg_sum _ _ _ _
  have e : ending.length = 81 := output_size _ _
  have layout : file false ts slots code = head ++ (pre ++ (args ++ (code ++ ending))) := by
    unfold file ImageBytes.executable program setup
    simp only [ImageBytes.trailer,Bool.false_eq_true,↓reduceIte,List.append_nil,List.append_assoc]
    rfl
  unfold ErrorPaths
  rw [layout,List.length_append,List.length_append,List.length_append,List.length_append,h,p,a,e]
  refine ⟨?_,?_,?_⟩
  · rw [show 176 + (27 + (argBytes false ts + (code.length + 81))) - 14 =
        head.length + (pre.length + (args.length + (code.length + 67))) by omega]
    rw [← List.drop_drop,List.drop_left,← List.drop_drop,List.drop_left,
        ← List.drop_drop,List.drop_left,← List.drop_drop,List.drop_left]
    rfl
  · rw [← h,List.drop_left]
    exact ⟨code.length + 67 + argBytes false ts + 4,rfl,by omega,by omega⟩
  · rw [show 203 = head.length + pre.length by omega,← List.drop_drop,
        List.drop_left,List.drop_left]
    simp only [p,h]
    rw [show 176 + (27 + (argBytes false ts + (code.length + 81))) - 14 - 203 =
        argBytes false ts + (code.length + 67) by omega]
    exact blocks _ _ _ _ (by omega)

theorem accepted_paths {i : Verdict.Input} {book : VerifySource.Book}
    {root : VerifySource.Method} {image : List Nat}
    (ok : Verdict.DirectElf i book root image) : ErrorPaths root.types image := by
  obtain ⟨_,_,_,file,_⟩ := Verdict.elf_sound ok
  have limit := (accepted_size ok).2
  have body : (Certificate.machineBytes root.body).length ≤ 30 * root.body.code.length + 7 :=
    code_size root.body.code root.body.arity root.body.output none
  rw [file]
  apply paths
  simp only [capacity,area,inputSize,Bool.false_eq_true,↓reduceIte] at limit
  omega

end Sator.OperaLinux
