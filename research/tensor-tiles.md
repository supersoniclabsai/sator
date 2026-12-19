# Contiguous columns in native tensor products

The CPU executor multiplies row-major matrices with shapes `M × K` and `K × N`. A single output cell must consume the inner coordinate in order. Different columns can advance together. The previous four-row, 32-column loop clipped both axes in every tile. Variable inner slice lengths can obscure the constant trip count that a vectorizer needs. Revisiting the input row for every short strip also costs address calculations and loads.

## Candidate schedules

Measure a whole contiguous row against fixed rectangles of several widths. In a rectangle with origin `(r, c)`, keep a private sum for each of the live `min(H, M - r) × min(W, N - c)` cells. A full rectangle can borrow fixed-length contiguous weight slices and share them across input rows. Clip a short right or bottom edge before any read or write. A one-row rectangle spanning the result is a special case. Do not append arithmetic on zero padding.

Keep the [existing worker partition](tensor-native.md#work-distribution-and-arithmetic). Each worker has exclusive ownership of whole destination rows, including a possible short final block. Tile heights apply inside that private block. The compiler supplies validated shapes, immutable operands and disjoint output storage. Two operands may refer to the same input. Reusing caller-managed storage must give the same result regardless of stale contents. Cap a tile at 1,024 scalar sums, at most 4 KiB for F32 or 8 KiB for F64. This bounds the accumulator storage, excluding the compiler's stack frame and ordinary thread overhead.

## Correctness boundary

The [tile model](../proof/TensorTiles.lean) connects each live lane to an ordered scalar fold for arbitrary operations. For ascending `k` starting at zero, multiply `x[i,k]` by `weights[k,j]` and add that product to the running sum. Start from positive zero. Add a broadcast bias only after the final term, then apply optional ReLU. A nonpositive argument to ReLU produces positive zero. Normalize NaNs only on publication. The [binary32](tensor-bytes.md) and [binary64](binary64.md) premises require a common arithmetic specification, separate rounding of multiplication and addition, gradual underflow and no reassociation. Distinct intermediate NaN payloads may agree at publication.

Check coverage, address bounds and unique write ownership for full and clipped tiles. The model assumes successful execution, valid shapes, a non-expanding bias, non-overlapping output and correct host arithmetic. It leaves compiler optimization, actual hardware, timing and the correspondence between emitted machine code and the model outside its claim. Keep the checked plan, workspace, source binding and Wasm bytes unchanged.

## Measurement plan

Use an F32 product of two 256 × 256 matrices, a row bias and ReLU. Compare the emitted program before and after the change with a fixed-width Rust loop using the same driver, compiler flags, ordered multiply and add, inputs and thread caps. Include irregular dimensions, tails, singleton broadcasts, nonintegral inputs, exceptional values and F64. Check every output word before reporting times.

On Linux pin one logical CPU per physical core. Rotate the programs on one and four cores. Report internal execution separately from process start, input and output. Keep all samples after warmup. Record the host, compiler, dimensions, seeds and exact bytes checked. Treat gains as specific to the measured workload.

## Selected schedule

The [native loop](../src/tensor/standalone/runtime.rs) shares four consecutive weight rows across up to four result rows and 64 adjacent columns. A complete rectangle has constant bounds. Partial rectangles use their exact live dimensions. The 256 sums take 1 KiB for F32 and 2 KiB for F64. Four borrowed slices describe the weights without copying them. Each lane keeps one running sum through a group of four inner terms and visits any remaining terms in order. This reduces trips through the accumulator array without changing addition order.

Exploratory runs compared a full-row accumulator and narrower rectangles with one, two or four rows. Sharing weights across four rows and keeping 64 contiguous columns worked well on the square F32 layer and on clipped products. [The recorded comparison](../benchmarks/tensor_tiles/README.md) reruns the selected loop, the previous runtime and a fixed-shape Rust row on five cases. The [CPU tests](../tests/tensor_native.rs) check that short suffixes preserve separate rounding and that a caller can reuse storage across calls.
