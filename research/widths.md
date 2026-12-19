# Unsigned words for fixed-width circuits

## Surface type and representation

Every type from `U1` to `U32` denotes a separate unsigned bit-vector width. Keep `Bool` distinct from the one-bit integer. The type of a parameter or declared result fixes the width. The type of a local follows its initializer. Literal words may adopt the width of an expected operand if their value fits without losing a bit. An explicit constructor such as `U8(…)` keeps the low eight bits of a word expression. A conversion to a wider width zero-extends. Reject mixed widths without a conversion. Never convert a Boolean to an integer implicitly.

[Lean's bit-vector definitions](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/BitVec/Basic.lean) make unsigned multiplication modular at the operand width. The [bit-vector lemmas](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/BitVec/Lemmas.lean) connect resizing, masking and logical shifts. Use these to relate width-indexed semantics to ordinary 32-bit instructions. This permits arithmetic, equality, ordering, bitwise operations and control flow to share one core with the existing compiler.

The ABI transports every unsigned word in a 32-bit slot. A public method masks a narrow parameter at entry, even if the host supplies high bits. This **truncates raw inputs**. Check literals used at typed source call sites before lowering and require an explicit cast to truncate a literal. Keep the initial foreign-library mode restricted to the existing U32 and Bool declarations. Wider transport also means a directly exposed HDL port remains 32 bits. A physical wrapper may wire only the declared low bits once its connection is verified.

A legal n-bit argument has a representative in the ABI by zero extension. Masking every possible 32-bit input therefore covers exactly the intended n-bit domain, with repetitions. The same reasoning applies to universal laws. It depends on masking before all reads, including aliases, comparisons, arguments and early returns. The theorem cannot certify the printer or a downstream circuit implementation by itself.

## Operations and shifts

Mask the results of narrow addition, subtraction and multiplication. Bitwise operators preserve high zeroes when both operands share the width. Unsigned comparisons of zero-extended arguments preserve their order. A branch joins only values of one common width, with the same fitting-literal rule as binary arithmetic.

Require a literal shift amount below the operand width. This makes the invalid domain explicit and avoids inheriting host arithmetic behavior. Multiplication by a power of two followed by truncation gives a logical left shift. The initial logical right-shift fallback inspects each retained source bit with AND, compares against zero, routes its destination mask with a select and ORs the parts. For a shift by k on an n-bit word this visits n minus k positions. Zero shift is the identity. Bound expansion in the frontend and avoid repeatedly expanding shared subexpressions.

This decomposition is suitable for checking and digital synthesis. It can cost many instructions on a CPU. A dedicated logical shift in the scalar IR, machine selector and Wasm emitter should replace the fallback once all those targets have a shared checked semantics. Measure actual assembly before claiming an efficient shift. Keep tests over all small words and boundary counts in addition to general proofs over arbitrary widths.
