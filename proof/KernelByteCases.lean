import KernelLinearBytes

/-! Synthetic words and frame. Check byte order independently of the
    encoder, and examine both edges of the physical address range. -/
namespace Sator.KernelSource.Web.Machine.Linear.ByteCases

def fresh : Address.Memory := fun _ => some 0
def marked := Heap.write (Heap.write fresh 0 0x80030201) (word (heapEnd-4)) 0x1122ff00

#guard (List.range 5).map (byteAt marked) == [some 1,some 2,some 3,some 128,some 0]
#guard (List.range 6).map (fun i => byteAt marked (heapEnd-5+i)) ==
  [some 0,some 0,some 255,some 34,some 17,none]
#guard loadLE (byteAt marked) 0 == some 0x80030201
#guard loadLE (byteAt marked) (heapEnd-4) == some 0x1122ff00
#guard (loadLE (byteAt marked) (heapEnd-3)).isNone

def scan : String :=
  "kernel def main(xs: Array(U32), ys: Mut(U32)): U32\n  ys[0] = xs[0]\n  return ys[0]\nend\n"

def rejectionCheck : Bool := Id.run do
  let .ok book := read scan | return false
  let .ok methods := translate book book | return false
  let wasm := image methods "main" 0
  let input := [1,0,0,0,1,2,3,128,1,0,0,0,0,0,0,0]
  let output := [1,2,3,128,1,0,0,0,1,2,3,128]
  let .ok 1 := Invocation.verify scan "main" wasm input output | return false
  for i in [:output.length] do
    let changed := output.set i ((output[i]?.getD 0) ^^^ 128)
    match Invocation.verify scan "main" wasm input changed with
    | .error _ => pure ()
    | .ok _ => return false
  return true

#guard rejectionCheck
end Sator.KernelSource.Web.Machine.Linear.ByteCases
