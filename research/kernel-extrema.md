# Selecting a floating-point extremum

The [native emitter](../src/kernel/rust.rs) calls `minimum` and `maximum` in [ROTAS](../src/kernel/rotas.rs) for scalar `F32` and `F64`. Integer calls go through `std::cmp`. The floating-point helpers must select an operand even when a comparison is unordered.

| Inputs | Minimum | Maximum |
| --- | --- | --- |
| Left smaller | Left | Right |
| Equal, including both signs of zero | Left | Left |
| Left greater | Right | Left |
| Only left is NaN | Right | Right |
| Only right is NaN | Left | Left |
| Both are NaN | Right | Right |

The original rule returns the right operand if the left is NaN. Otherwise it keeps the left when the right is NaN or the left wins a non-strict comparison. A strict comparison in the opposite direction already returns false for a NaN on the right and for a tie. Select the right operand for a minimum exactly when the left is NaN or `a > b`. For a maximum use `a < b`. This removes the explicit self-comparison of the right operand. The instruction count and cost depend on the host compiler and CPU.

## Model and trust

The [Lean proof](../proof/KernelExtrema.lean) separates comparison keys from the bits returned. For each IEEE format, use the unsigned magnitude bits as an integer key, negated when the sign bit is set. Both zeros have key zero. Infinities bound all finite keys. A magnitude above infinity has no key. Comparisons involving a missing key are false. The proof compares the two selection rules for arbitrary keys and payloads, so even equal keys can carry distinct bits.

Assume the host implements these comparisons, including gradual underflow, unordered NaNs and non-trapping comparisons, and copies the selected operand unchanged. The rule relies on a total order among self-comparable inputs. Arbitrary [partial orders](https://doc.rust-lang.org/std/cmp/trait.PartialOrd.html) can violate that condition. The model leaves instruction selection, floating-point exception flags, compiler correctness and device backends outside its scope. The [binary64 reference](../proof/Soft64.lean) uses the same strict selection rule.

## Checks

Compare the embedded functions against an integer oracle before publication, including both signs of subnormals, infinities and quiet and signaling NaNs with distinct payloads. Test all four signed-zero pairs. Check a compiled kernel separately through `bits` and `bits64`, which publish a single quiet NaN per format and retain zero signs. Regenerate binary64 evidence after changing the embedded runtime because verification compares the complete Rust source.
