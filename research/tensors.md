# Dense tensor MIR

## Entry contract

The tensor frontend elaborates static methods from `.sator` source. The tensor representation is a contiguous, positive, two-dimensional array of IEEE binary32 or binary64 values. A type records its element kind, rows and columns in the form `Tensor(F32, rows, columns)` or `Tensor(F64, rows, columns)`. Inputs, intermediates and the output share one element kind per method. Use `Shape::typed` to select a kind in Rust. `Shape::new` defaults to F32. Use `run64` or `run_into64` for F64. Both extents are decimal integers. A method declares all input types and its result type. Its body consists of single assignments followed by a tensor expression. Calls and nested calls use parentheses. A binding is visible after its right-hand side. No device, pointer, address arithmetic or host expression enters the syntax.

The checked graph assigns one id and one shape to each producer. The following operation contracts are deliberately specific.

| Operator | Input condition | Result |
| --- | --- | --- |
| `matmul` | Left columns equal right rows | Left rows by right columns, increasing inner index |
| `add`, `sub`, `mul` | For each axis, extents equal or one extent is 1 | Maximum along each axis, using index zero on singleton axes |
| `relu` | One tensor | Same shape, nonpositive inputs mapped to positive zero, NaNs propagated |
| `transpose` | One tensor | Exchange the two axes |
| `sum_rows` | One tensor | Reduce the row index from zero upward, one row remains |
| `sum_cols` | One tensor | Reduce the column index from zero upward, one column remains |

The [MatMul](https://onnx.ai/onnx/operators/onnx__MatMul.html), [Add](https://onnx.ai/onnx/operators/onnx__Add.html) and [Relu](https://onnx.ai/onnx/operators/onnx__Relu.html) operator specifications motivate these shape rules. Restricting the initial domain to contiguous rank two makes bounds and aliasing explicit. Importing an arbitrary strided external buffer still requires its own validation and lifetime model. In particular a broadcast alias is readable but cannot identify independent writable elements.

## Checked geometry and resources

For shape (m,n) use address i × n + j. Establish that every legal pair maps below m × n and that equal addresses imply equal coordinates. Check the area before allocation under a limit of 2²⁴ elements per tensor. Every index calculation uses mathematical nonnegative offsets validated before conversion to a machine index. A workspace is a monotonically allocated sequence of intervals, with a total limit of 2²⁶ elements. Allocate a distinct interval for each materialized intermediate. The last kernel uses the output buffer directly. An identity result is a copy. All operands are immutable during their use. A [Wasm instance](tensor-wasm.md) retains its memory between calls. Each invocation writes every live intermediate before reading it.

Compute final-use counts from the observable result backward. A pure value outside the demand cone has no consumer. A matrix product can be computed immediately before an additive bias if its shape matches the sum and its sole live use is the left operand of that sum. The bias may use either singleton dimension. A following ReLU can consume the accumulated result directly when it is the only live consumer. Shared values retain their own output interval. Verify the exact order product, bias, then activation. Moving the bias to the initial accumulator changes rounding.

## CPU and device schedules

On CPU keep a small register tile over adjacent output columns, sharing the current row of the right matrix across multiple rows of the left. Parallelize disjoint row blocks if enough work exists. The planner cannot split one dot product and reorder its partial sums in strict mode. A full tile and a clipped edge tile execute the same reduction domain. Use vectorizable independent columns. Avoid packing and dispatch costs for short inputs.

The [CUDA programming guide, section 3.2.5](https://docs.nvidia.com/cuda/archive/12.8.1/cuda-c-programming-guide/index.html#shared-memory) describes cooperative loading of two input tiles into shared memory. [CUTLASS GEMM](https://docs.nvidia.com/cutlass/latest/media/docs/cpp/efficient_gemm.html) details the trade-off among occupancy, reuse and register pressure. Start with 16 by 16 threads. A one-dimensional grid enumerates output tiles, avoiding a separate grid height limit. Each thread has one output coordinate and one slot in each shared array. One synchronization follows guarded reads and another precedes reuse. All lanes participate in both barriers. Mask edge stores. Loop only over valid inner indices in the final tile. Multiplying padded zeros can change signed zero or NaN behavior. A different tile width requires the same coverage, bounds, synchronization and resource checks.

Treat each scalar multiply and add as separate round-to-nearest-even operations. Preserve their order across tiles. [NVIDIA's floating-point guide](https://docs.nvidia.com/cuda/archive/12.8.1/floating-point/index.html) explains the effect of contraction. [Single precision intrinsics](https://docs.nvidia.com/cuda/archive/12.8.1/cuda-math-api/cuda_math_api/group__CUDA__MATH__INTRINSIC__SINGLE.html) provide `__fmul_rn` and `__fadd_rn` with independent rounding. The corresponding F64 intrinsics are `__dmul_rn` and `__dadd_rn`. For native C use IEEE binary32 or binary64, default rounding and [disabled contraction](https://gcc.gnu.org/onlinedocs/gcc/Optimize-Options.html) with `-ffp-contract=off`. Do not use fast math or flush-to-zero modes. Preserve NaN classification without assuming a portable payload. The Lean proof can quantify over arbitrary scalar operations in sequence, so it requires neither real-number associativity nor an axiom identifying arithmetic with exact reals. Hardware conformance remains an assumption.

## Native interfaces

`sator build` produces a [CPU executable](tensor-native.md) by default. With `--target cuda` it embeds the assembled device image in a [C11 program](tensor-program.md). Both executables accept comma-separated matrices or packed little-endian words with `--raw`. Use `sator lib` or `emit :library` for a shared library. An explicit `-o` ending in `.so`, `.dll` or `.dylib` also selects a library when the project declares no products.

The C and CUDA source emitters use a fixed symbol prefix followed by a checked source identifier. The host passes an array of input pointers, corresponding element counts, input count, output pointer and element count, workspace pointer and available element count. The source emitted by `sator cuda` additionally takes a stream. Input pointer tables and size metadata remain on the host. Its `float` or `double` buffers are device addresses. The [driver library](tensor-driver.md) built with `sator lib --target cuda` accepts host buffers and synchronizes internally. Shapes and workspace size come from the checked function. Permit sharing between read-only inputs. Reject null, misaligned, incorrectly sized or overlapping writable buffers. Even a successful descriptor check assumes valid backing storage, trusted foreign callers and device compatibility.

A CUDA launch status checks submission. Keep all buffers and the stream live through synchronization before reading the result, freeing memory or reusing the workspace. The stream serializes dependent kernels. Test the generated translation units with an independent C compiler and CUDA compiler. Differential cases must cover odd shapes, inner dimensions crossing tile boundaries, aliases, all broadcast axes, floating-point cancellation, signed zero and shared intermediates. Validate actual execution on GPU separately from compilation. A software model of tile scheduling can catch omitted terms but cannot detect device races or predict accelerator throughput.

## Initial CPU measurements

On 2026-12-18 a Linux x86-64 build with Rust 1.100.0, LLVM 23.1.5 and Cargo release defaults ran on one pinned logical core of an Intel Xeon Platinum 8488C. Both paths reused output storage and performed matrix multiplication, row bias addition and ReLU. The reference loop visited row, column and inner index in that order. The tiled path used the same increasing inner index. Inputs came from a 32-bit linear congruential generator with multiplier 1664525 and increment 1013904223. Initial states were 44, 55 and 66 respectively. The signed interpretation of each updated word was converted to binary32 and multiplied by 10⁻⁹. The comparison alternated path order, discarded three warmups, timed eleven repetitions per path and required identical output bits on every repetition. Parsing, planning and allocation of output storage were outside the timing interval.

| Rows × inner × columns | Reference median in µs (range) | Tiled median in µs (range) | Ratio |
| --- | ---: | ---: | ---: |
| 97 × 65 × 127 | 359 (339–386) | 136 (124–162) | 2.64 |
| 256 × 256 × 256 | 11751 (11664–11841) | 2417 (2368–2932) | 4.86 |
| 321 × 255 × 319 | 15361 (13902–16195) | 4479 (4354–4684) | 3.43 |

These measurements compare the two internal CPU schedules for three specific shapes on a shared host. They establish no cross-language or accelerator ranking. Native C differential tests on the same host checked output bytes and invalid descriptors. CUDA 12.8.1 compiled translation units for sm_80 and produced PTX containing a barrier. [Later device tests](tensor-program.md#running-and-validating) exercised standalone programs built from direct PTX on a Tesla T4.
