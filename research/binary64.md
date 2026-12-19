# Binary64 kernel observations

A kernel uses a 64-bit register for a double. The two-word transport order is low word first. A GPU tuple field at plane `p` uses planes `p` and `p+1`. With `n` active lanes, lane `i` writes word slots `p*n+i` and `(p+1)*n+i`. These addresses must be distinct, in range and observable in that order. The caller must allocate the full set of planes and must check the lane count and address arithmetic before launch.

A bit observation maps any exponent of 2047 with nonzero fraction to the positive quiet NaN `0x7ff8000000000000`. Other patterns, including signed zeros and infinities, survive unchanged. Splitting and reassembling a raw value is lossless before observation. After observation, repeating the operation is idempotent.

The [Lean model](../proof/Binary64.lean) compares shift-and-mask host operations to concatenation and extraction of device words. It assumes the IEEE binary64 classification of bit patterns. It does not establish IEEE arithmetic, compiler flags, GPU driver behavior or successful execution on physical hardware. The [kernel tests](../tests/f64.rs) exercise selected arithmetic results on the CPU and inspect the emitted device code.

## Tensors

Each F64 argument and result uses contiguous row-major doubles. The same NaN publication rule applies to arithmetic, transpose and identity. Calls to the C interface take element counts. Tensors contain up to 2^24 elements each and workspace uses at most 2^26 elements. Each scalar occupies eight bytes. Each product accumulates separately rounded products in increasing index order. Reductions preserve that order across groups of four. Use round-to-nearest-even, gradual underflow, no fast math and no contraction (`-ffp-contract=off` for C).

[Tensor64.lean](../proof/Tensor64.lean) proves that the mask used for publication agrees with the exponent and fraction test. It bounds live byte offsets within global and scratch buffers and the PTX product and transpose tiles. The allocation and staging lemmas assume validated buffer sizes and argument counts.

`outputs_equal` compares row-major lists of 64-bit words for any two engines and either reduction schedule on the same expression and inputs. The expression covers input, broadcasting, add, subtract, multiply, transpose, ReLU, either sum axis, matrix product and optional bias and activation. Each engine must satisfy `Strict` for the same reference operations, including its behavior on NaNs and signed zeros. The proof uses the product tile and unrolled reduction order theorems. It assumes the checked shapes and expression, the mapping of emitted instructions to operations and adherence to the arithmetic rules. It does not prove the frontend, physical execution or IEEE conformance of a particular device.

[Integration tests](../tests/tensor64.rs) exercise the Rust and compiled C paths and check emitted GPU code. Assembling PTX or compiling a CUDA translation unit leaves hardware execution and synchronization to be tested on a device.

## Integer arithmetic reference

[Soft64.lean](../proof/Soft64.lean) interprets every finite binary64 magnitude
as a natural number of units of 2⁻¹⁰⁷⁴. For addition and subtraction the
integer counts share a scale. For multiplication, division and decimal
conversion the model forms an exact ratio and rounds once. For square root
it compares the squared midpoint with the exact radicand. Signed zeros,
infinities and NaNs have explicit cases.

Lean proves a half-step error bound with ties to even for the integer
rounding operation, the significand range before rounding, the square root
interval and an exact sign-and-magnitude round trip for every finite input.
[Soft64Tensor.lean](../proof/Soft64Tensor.lean) proves the tensor engine laws
for these specific operations and equal published bits under the two
modeled schedules. This instantiation needs no hardware arithmetic premise.
Applying the result to an actual device still requires the device and
compiler to implement these operations. A complete formal comparison with
the IEEE 754 standard remains open.

Run `python3 tools/check_soft64.py` to compare 5,704 synthetic rows with
host arithmetic. The corpus includes boundary encodings, signed NaNs, exact
decimal midpoints and seeded random words. Comparisons use canonical NaNs
and preserve the sign of zero.

## Independent replay

The [binary64 checker](independent-verification.md#binary64-kernels) uses
the integer reference for both source evaluation and decimal observations.
The [regression suite](../tools/check_float_verdict.py) runs a recursive
kernel with one and four ROTAS threads. Synthetic mutations include a
different program with the same output at the chosen input, edited
snapshots, a false law, changed Rust text, a one-ulp error and a zero with
the wrong sign.
