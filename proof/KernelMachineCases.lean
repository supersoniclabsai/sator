import KernelStore

/-! Synthetic instruction tests. Use a small existing memory for accesses,
    full-size limits for allocation, and reject malformed control flow. -/
namespace Sator.KernelSource.Web.Machine.Cases

def test (code : Code) (h : Store := #[]) (fuel : Nat := 200) : Option (List W × Store) := do
  let f ← prepare ⟨[],.word,1,code⟩
  run #[f] 0 [] h fuel

#guard test [.const 0,.const 1,.address,.const 7,.store,
    .const 0,.const 1,.address,.load,.ret] #[2,3,4] == some ([7],#[2,3,7])
#guard (test [.const 0,.const 2,.address,.load,.ret] #[2,3,4]).isNone
#guard (test [.const 0,.const 0,.address,.load,.ret] #[0]).isNone
#guard (test [.const 1,.load,.ret] #[1,2]).isNone
#guard (test [.const 0,.const 7,.store,.const 1,.ret]).isNone
#guard (test [.const 0xffffffff,.const 7,.alloc,.ret]).isNone
#guard (test [.const 5,.const 0,.div,.ret]).isNone
#guard (test [.const 5,.const 0,.rem,.ret]).isNone
#guard test [.const 1,.const 63,.shl,.const 30,.shr,.ret] == some ([2],#[])
#guard test [.const 0,.cond true,.const 5,.const 0,.div,.otherwise,
    .const 9,.finish,.ret] == some ([9],#[])
#guard test [.loopStart,.get 0,.const 5,.alu .ge,.exitIf,.get 0,.const 1,
    .alu .add,.set 0,.repeatLoop,.get 0,.ret] == some ([5],#[])
#guard (test [.loopStart,.const 0,.exitIf,.repeatLoop,.const 0,.ret]).isNone
#guard (test [.cond true,.const 1,.finish,.ret]).isNone
#guard (test [.call 0,.ret] #[] 1024).isNone
#guard (test [.call 2,.ret]).isNone
#guard (test [.get 1,.ret]).isNone
#guard (test [.drop,.ret]).isNone
#guard (test [.const 1,.const 2,.ret]).isNone

end Sator.KernelSource.Web.Machine.Cases
