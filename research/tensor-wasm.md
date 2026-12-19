# Portable execution of tensor methods

A layer with three 256 by 256 binary64 matrices already needs 1.5 MiB of input. Command lines cannot carry that reliably. A compiled method should work on a contiguous sequence of binary words, including in a browser, without a package manager, a parser in the inference process or a moving heap. The existing [dense tensor contract](tensors.md) fixes the order of the words, the reduction order and the shapes of all intermediate values.

## Boundary and layout

Use the [WebAssembly core binary format](https://webassembly.github.io/spec/core/binary/index.html) with one fixed, private memory and no import, start function or shared memory. The caller owns the instance. Export the memory as `memory`, immutable i32 dimensions and byte counts, and one function with the names `run` and `st_tensor_<entry>`. Give it the input byte count as its sole i32 argument. Compare it for equality before the first store. Trap on a mismatch and return the unsigned byte offset of the result on success. The length is the caller's claim. A module cannot detect an incomplete copy if the caller falsely supplies the expected length.

Place the inputs consecutively from zero, then all live non-final destinations in evaluation order, then the result. No padding separates matrices. Every offset is in elements until conversion to bytes. The same packed input and output are suitable for the native executables' `--raw` mode. Values are IEEE binary32 or binary64, little endian, in declaration order and then row-major order. No file header, lengths or sidecar are required. Normalize every output NaN, including direct copies. Keep all other bits, including signed zero.

Expose `input_count`, `input_bytes`, `output_offset`, `output_bytes`, `element_bytes`, `output_rows`, `output_cols` and `input0_offset`, `input0_rows`, `input0_cols` and so on for each input. The reference for memory and i32 addresses is the [core execution specification](https://webassembly.github.io/spec/core/exec/instructions.html#memory-instructions). Interpret i32 pointers as unsigned. Require the entire frame to fit in 65,536 pages of 65,536 bytes. Prove page coverage after rounding up. Keep the [source limits](tensors.md) on shape and scratch size. Bound the number of declared inputs and materialized stages by 4,096 each for the portable emitter. A host may fail to allocate a valid memory.

## Code generation

Give an operation one writer for each live output coordinate. An identity entry uses an explicit publishing copy. Use nested counted loops and the fixed memory offsets in each load and store. The module's code size depends on the operation graph, not on the number of matrix elements. Use the base instruction set so that an engine can instantiate the module without a SIMD extension.

For matrix multiplication, process complete groups of four adjacent columns together. Load a left element once per inner index and maintain four independent accumulators. Handle the remaining columns with a scalar loop starting after the last full group. The product length is exactly the number of columns on the left. Each lane uses separate multiply and add instructions in increasing inner-index order. Never preload bias or split an individual dot product into partial sums. Check broadcasting on both axes. Clip the last group without adding a padded zero or accessing another row. Prove coverage, uniqueness, stride arithmetic and preservation of each lane's ordered fold for arbitrary scalar operations.

The [numeric instructions](https://webassembly.github.io/spec/core/exec/numerics.html) allow different NaN payloads. Select a positive canonical quiet NaN on publication whenever a value fails equality with itself. For ReLU select positive zero on an ordered less-than-or-equal comparison with zero and retain the input on unordered comparisons. The [binary32](tensor-bytes.md) and [binary64](binary64.md) models express equivalent outcomes under the stated arithmetic premises.

## Review and rejection

Before code generation, prove bounds for every operand and destination, freshness of each write and initialization of every read. Express the program as a list of stages over checked blocks. Require each operand to have the exact base and dimensions of an input or a prior output. Check the shape rule, fusion flags and destination for every stage. A verified procedure needs a nonempty plan and must finish at its designated output. Prove that the accepted frame protects the caller's input and excludes stale workspace reads on a later invocation.

For a concrete method TENET should check the plan in Lean and replay the resolved source from data. Reconstruct binding order, uses, dead-code elimination, fusion and layout independently. For Wasm compare the entire emitted file with a second encoder including the type section, memory limit, globals, function body and both entry names. Reject changed code, shape, method, offset, control flow or trailing bytes before publication. No project text may introduce proof syntax. Keep the kernel's proof of the plan separate from executable checks of the source and file. A matching encoder does not by itself verify an engine's implementation of floating point. The proof boundary for CPU and CUDA excludes native instruction selection, host runtimes, drivers and system calls.

Validate direct returns, both precisions, signaling NaNs, infinities, subnormals, signed zeros, cancellation, clipping, late bias, shared intermediates, broadcasts, rectangular transposes, row and column sums, fused layers, repeated invocations, wrong lengths and altered artifacts. Differential tests should compare output bytes directly across CPU, WebAssembly and a physical CUDA device. Include cases that would change under contraction or reassociation.

## Reproduce a complete build

The [classifier](../examples/classifier/main.sator) maps two rows of features to two scores per row. The first layer has five hidden units, so the matrix product uses a four-column group and a one-column tail. Its parameters come from the caller. The [manifest](../examples/classifier/sator.sator) selects the entry, enables verification and requests four build products. With SATOR on PATH, rustc and Lean 4.36.0 installed, run the following from the repository root.

```sh
sator build examples/classifier
node examples/classifier/predict.mjs
```

The [Node caller](../examples/classifier/predict.mjs) uses the same values as this invocation of the native executable. On Windows use the file ending in `.exe`.

```sh
examples/classifier/build/classifier 2,-1,-1,2 1,0,-1,0,1,0,1,0,-1,1 0,0,0,0,-0.5 1,0,0,1,0,1,1,0,1,1 0.25,-0.25
```

Both commands print the two score vectors.

```text
3.75,0.25
0.75,3.25
```

The five matrices contain 4, 10, 5, 10 and 2 binary32 elements. The first 124 bytes hold the inputs, the next 40 hold the hidden activations and the last 16 occupied bytes hold the four returned scores. The compiler also writes the PTX and the checked Lean script. On a CUDA host, `sator build examples/classifier --target cuda` selects the GPU executable for the binary product. The [GPU build](tensor-program.md) needs the CUDA toolchain. Preserving both executables is possible by building the GPU version separately with `sator build examples/classifier/main.sator --target cuda -o predict-gpu`.

## What a reviewer can check

| Evidence | Scope |
| --- | --- |
| [Memory](../proof/TensorMemory.lean) | Layout, freshness, initialized reads, bounds, fixed pages, length traps, input preservation and reuse |
| [Source](../proof/TensorSource.lean) | Separate tokenizer, parser, type checker, use counts, contraction of private products, elimination of dead results and scheduling |
| [Wasm](../proof/TensorWasm.lean) | Second byte encoder, file uniqueness for the selected source and entry, section boundaries and lane offsets |
| [Portable execution](../proof/TensorPortable.lean) | Equal output bytes of the three schedule models on every correctly sized raw frame, including every NaN payload, and rejection of all other lengths |
| [Concrete certificate](../proof/TensorReview.lean) | Safety of this plan, exact Wasm bytes and the two conditional agreement statements in a single kernel-checked theorem |

`tenet prove` and `--verified` use a generated script containing the selected entry, resolved source snapshots encoded in hex, explicit plan data and all Wasm bytes. The Lean kernel checks `stTensorReview` with `decide +kernel` on the safety and byte equations. An executable `#guard` reprocesses the source. The theorem `stTensorSource` shows that a successful replay and the certificate imply direct acceptance. The source check trusts the Lean evaluator. The build also trusts project resolution and header removal. The proof generator caps the Wasm in a concrete certificate at 64 KiB. Proof checking can hit resource limits for complex plans. A failed check stops the build before publication. A single project build reuses its checked buffer across all its requested products.

To review a received file using a trusted installation or a separately reviewed checkout, use either command below. Both pass the original files as data to [the independent driver](../verifier/TensorMain.lean). No generated proof, native object or project code is loaded into the reviewer. The Python route does not invoke the Rust compiler or SATOR.

```sh
tenet verify examples/classifier/main.sator --tensor --entry classify --wasm examples/classifier/build/classifier.wasm
python3 tools/verify.py examples/classifier/main.sator --tensor --entry classify --wasm examples/classifier/build/classifier.wasm
```

Supply plain `.sator` files without headers or `require` lines. Pass all resolved methods explicitly, up to 1,024 files and 16 MiB combined. The entry defaults to `main`. The driver accepts regular Wasm files up to 8 MiB, audits the general theorems and compares every byte with the independently reconstructed module. It skips execution of the received code. The same computation can legitimately have several source spellings. Changes to a comment or an unused binding need not change the selected schedule.

The agreement theorem assumes the same strict arithmetic specification for all engines, including subnormal handling, ordered operations and ReLU. It assumes successful driver operations and an accurate input copy and length. It covers the raw result. Decimal parsing, formatting, OS I/O and the implementations of native compilers, Wasm engines and floating-point hardware remain outside the proof. The model for the Wasm schedule and the second byte encoder are separate. Acceptance does not prove the instruction semantics of the emitted loops.

## Measurements and negative tests

```sh
cargo build --locked --bins
cargo test --locked --test tensor_wasm --test tensor_review -- --include-ignored
python3 tools/check_tensor_wasm.py target/debug/sator
python3 tools/check_tensor_gpu.py target/debug/sator --wasm --sanitize
```

The final command requires a compatible CUDA device and Compute Sanitizer. On Linux x86-64 with Node 24.24.0 and a Tesla T4 running CUDA 13.5, 14 programs agreed on 207,336 result bytes per round across the CPU executable, CUDA, Wasm and independent oracles. The CUDA executable repeated every raw trial three times. All 14 memory checks completed without errors and all 84 invalid CUDA invocations failed without publishing results. The Wasm tests also tried four incorrect sizes for each module, preserved the original inputs, filled unused memory with distinct patterns and ran three calls on each instance. The CPU and Wasm comparison and independent review also passed on Windows with Node 24.22.1. Two separate builds of the classifier on Linux and Windows produced the same 1,164-byte Wasm file.

The independent checks reject nine mismatches, including another valid module that gives the same answer on an all-zero input. The [Rust tests](../tests/tensor_wasm.rs) execute 22 additional modules with Node, including 4,096 declared inputs and 4,096 live stages. They inspect the last representable binary64 address, `0xfffffff8`, without requiring the host to allocate 4 GiB.
