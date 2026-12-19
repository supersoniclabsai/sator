import KernelLinearABI

/-! Synthetic decoded instructions. Observe actual words, including the
    untouched word beyond the second allocation. -/
namespace Sator.KernelSource.Web.Machine.Linear.Cases

def sample (code : Code) (fuel : Nat) : Option (List W × Nat × List W) := do
  let f ← prepare ⟨[],.word,2,code⟩
  let ((stack,s),_) ← runWith handle #[f] 0 [] ⟨word heapStart,fun _ => some 0⟩ fuel
  let words ← (List.range 6).mapM fun i => s.mem (word (heapStart+4*i))
  return (stack,s.top.toNat,words)

def interleaved : Code := [
  .const 2,.const 7,.alloc,.set 0,
  .get 0,.const 1,.address,.const 42,.store,
  .const 1,.const 0,.alloc,.set 1,
  .get 1,.const 0,.address,.get 0,.const 1,.address,.load,.store,
  .get 0,.const 0,.address,.load,.ret]

#guard sample interleaved interleaved.length == some ([7],heapStart+20,[2,7,42,1,42,0])
#guard (sample interleaved (interleaved.length-1)).isNone
#guard (sample [.const 1,.load,.ret] 3).isNone
#guard (sample [.const heapStart,.load,.ret] 3).isNone
#guard (sample [.const heapStart,.const 1,.store,.const 1,.ret] 5).isNone
#guard (sample [.const 0xffffffff,.const 9,.alloc,.ret] 4).isNone
#guard (sample [.const 0,.const 9,.alloc,.const 0,.address,.ret] 6).isNone

/-- A later store changes the returned buffer but cannot rewrite the
    captured value from the callee's return. -/
def calls : List Method := [
  ⟨[.shared],.owned,1,[.get 0,.call 1,.set 1,.get 1,.const 0,.address,
                      .const 99,.store,.get 1,.ret]⟩,
  ⟨[.shared],.owned,0,[.const 1,.get 0,.const 0,.address,.load,.alloc,.ret]⟩]

#guard transfers calls 0 [42,7] 17 ==
  some ([99],some [(1,false,[42,7]),(1,true,[42])])

end Sator.KernelSource.Web.Machine.Linear.Cases
