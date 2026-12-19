import FloatMachine

/-! Synthetic byte streams exercise the machine without going through
    source reconstruction or image equality. Run with tools/proofs.py. -/
namespace Sator.FloatSource.Machine.Cases
open WasmBytes

-- Two functions. The export calls the second function with its argument.
-- When the input is zero, the second function returns -1 without dividing.
private def exampleModule (second : Data) : Data :=
  let sig := [0x60,1,0x7f,1,0x7f]
  let first := [0,0x20,0,0x10,1,11]
  header ++ segment 1 ([2] ++ sig ++ sig) ++ segment 3 [2,0,1] ++
    segment 7 [1,1,120,0,0] ++ segment 10 ([2] ++ sizePrefix first ++ sizePrefix second)

private def safeDivide := [0,0x20,0,0x45,4,0x7f,0x41,127,5,0x41,12,0x20,0,0x6e,11,11]

private def result (ops : Data) (x : Nat) :=
  Machine.runModule (exampleModule ops) "x" [x]

#guard result safeDivide 0 == some (.word 0xffffffff)
#guard result safeDivide 3 == some (.word 4)
#guard result safeDivide 19 == some (.word 0)
#guard result safeDivide (2^32) == none
#guard Machine.runModule (exampleModule safeDivide) "y" [0] == none
#guard Machine.runModule (exampleModule safeDivide ++ [0]) "x" [0] == none
#guard Machine.runModule (exampleModule safeDivide) "x" [] == none

-- A bad opcode in the untaken branch still fails decoding.
#guard result [0,0x20,0,4,0x7f,0xff,5,0x41,0,11,11] 0 == none
#guard result [0,0x41,1,0x41,0,0x6e,11] 0 == none
#guard result [0,0x41,1,0x41,0,11] 0 == none
#guard result [0,0x41,0,5] 0 == none
#guard result [0,0x20,1,11] 0 == none
#guard result [0,0x41,0x80,0,11] 0 == none
#guard result [0,0x41,1,0x10,2,11] 0 == none
#guard result [0,0x41,1,0x10,1,11] 0 == none
#guard result [0,0x41,1,0xb8,11] 0 == none
#guard result [1,1,0x7c,0x20,0,0x21,1,0x41,1,11] 0 == none
#guard result [1,1,0x7f,0x20,0,0x21,1,0x20,1,11] 17 == some (.word 17)

end Sator.FloatSource.Machine.Cases
