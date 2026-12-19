# Tensor, GPU and hardware research

## Tensor types and storage

A tensor needs an element type, rank, shape, stride vector, offset, storage length, device and ownership mode. A tensor shape is part of its interface. A consumer that needs a static width may specialize a dynamic dimension after a checked equality guard. The fallback must report the mismatched dimension. Keep negative stride support behind a separate proof of both lower and upper accessible addresses.

For a row-major matrix with rows m and columns n, prove i × n + j < m × n for i < m and j < n. The machine implementation also checks that the product, byte count and base offset fit. A view with a zero stride is valid for broadcasting reads. A writable view needs injectivity of its indexing map. Materialize a separate destination when overlap is possible. Treat zero-length dimensions and empty reductions explicitly. Bound total scratch space independently of the output size.

The [DLPack header](https://github.com/dmlc/dlpack/blob/main/include/dlpack/dlpack.h) uses strides in elements and offsets in bytes. Preserve that distinction. A pointer without bounds and provenance cannot establish safe access. Validate device, version, dtype, alignment, extents, strides, lifetime and synchronization through a trusted adapter. Call a transferred deleter once after all work completes. An explicit copy is preferable when a read-only, byte-swapped, misaligned or unsupported device buffer cannot meet the contract.

## AI operators

[ONNX Gemm](https://onnx.ai/onnx/operators/onnx__Gemm.html) defines transposes, scalar factors and unidirectional broadcasting. The common dense layer with a row bias is one instance of this contract. Keep the general contract distinct from its fast paths.

| Operation | Static condition | Observable semantics to preserve |
| --- | --- | --- |
| Matrix product | Shared inner dimension, fresh writable output | Accumulate in specified order with specified precision |
| Elementwise map and bias | Broadcast axes equal or singleton | Match source indexing and rounding, including NaN |
| Activation | Declared scalar domain | Specify negative zero, saturation, infinity and NaN |
| Reduction and softmax | Valid axis, explicit empty policy | Specify grouping, exceptional values and error bound |
| Reverse differentiation | Typed primal operation with a checked adjoint | Sum contributions at fan-out, save or recompute needed intermediates |
| Search over circuits | Same interface, workload and fixed parameters for all candidates | Reject functional mismatches before ranking area, delay, energy or accuracy |

A strict floating-point contract fixes the reduction order and whether a multiply-add rounds once or twice. An approximate mode must state a numeric bound and domain. A real-number identity cannot prove floating-point equivalence. Integer quantization needs a proof of accumulator range, scale, rounding and saturation. Give tensor libraries the same foreign trust boundary as any external code.

## Scheduling

[Structured linear algebra operations](https://mlir.llvm.org/docs/Dialects/Linalg/) expose indexing maps for tiling and producer-consumer fusion. Use the same logical tensor description for a CPU loop nest, a device kernel and a library call. On CPU keep the inner dimension contiguous, tile to the relevant caches, and vectorize independent outputs before reassociating a sum. Account for conversion and packing latency. Specialize small shapes to avoid dispatch overhead.

For matrix multiplication on a GPU assign one output tile to a workgroup. Stage blocks of each operand with guarded global reads, fill inactive lanes with zero and synchronize before use and before reuse. Mask output stores. Every participating lane must reach each barrier uniformly, including those outside the final partial tile. [WGSL](https://www.w3.org/TR/WGSL/) requires synchronization and race freedom. One writer per output and disjoint workgroup scratch are proof obligations. Derive register, local memory and workgroup limits from the selected adapter. Choose tiles by measurement. Validate the generated shader in addition to executing it.

For irregular nets distinguish active-pair dispatch from dense tensor execution. Batch similar pure rules where doing so preserves observability. Keep tensors resident across compatible kernels and pass events through the ownership system. A result is readable only after its completion event. Compare latency including dispatch and copies, steady-state throughput, bandwidth, utilization and peak storage. A CPU or software shader run cannot establish physical GPU performance.

## Verilog and FPGA

Define the combinational subset over fixed-width unsigned bit vectors. Indicate the width and signedness of every port, literal and intermediate explicitly. Truncate at the same node as the language. Emit bitwise operations on words and single-bit controls for muxes. Prevent implicit extension through unsized literals. Maintain separate names for user symbols and generated wires. Reject cycles without an explicit delay, host calls, unsupported effects, unbounded dynamic allocation and unbounded recursion.

Prove equivalence to two-valued circuit evaluation at every output. A Verilog simulator also has X and Z. Specify known inputs and reject unknown outputs during testing. For sequential circuits represent reset, enable and clock as explicit events. Relate traces after the declared latency, including reset during activity and backpressure. A register move requires a trace proof. A clock enable and a physically gated clock have different electrical requirements. Do not infer physical timing or power from logical equivalence.

Verify emitted RTL by simulation, independent equivalence checks using [Yosys equivalence passes](https://yosyshq.readthedocs.io/projects/yosys/en/latest/cmd/index_passes_equiv.html), synthesis, place and route, timing and board tests. Require all equivalence cells proved. Exhaust small input domains, use symbolic checks for larger ones and compare generated netlists against the same reference. Pin device, clock, synthesis options and workload before comparing resource use. For design-space searches report the set of nondominated designs with actual area, timing and energy provenance. An analytic estimate, post-layout simulation and physical measurement are three different evidence levels.
