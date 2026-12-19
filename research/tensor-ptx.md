# Direct PTX for dense binary32 tensors

## Scope and machine contract

Lower the checked [tensor schedule](tensors.md) directly to PTX 7.0 for `sm_70` or newer, with 64-bit addresses. This path needs no CUDA C++ compiler. A CUDA driver may load the text or a compatible cubin assembled with `ptxas`. The [PTX instruction specification](https://docs.nvidia.com/cuda/parallel-thread-execution/) defines predicate guards, the exact thread geometry directive, shared memory, barriers, and floating-point rounding. The [CUDA best practices guide](https://docs.nvidia.com/cuda/cuda-c-best-practices-guide/index.html) explains coalescing, shared bank conflicts and padded transposes.

One scheduled operation becomes one entry. A method returning an input emits a copy entry. The last entry has the symbol `st_tensor_` followed by the validated ASCII method name. Earlier entries add an underscore and a zero-based stage number. Launch entries in the reported order on a single stream. Every entry receives the same argument list.

| Argument | Representation | Required storage |
| --- | --- | --- |
| Each declared input, in order | `.u64` device pointer | Its static number of elements of the declared width, row-major, read-only |
| Output | `.u64` device pointer | The static result area, writable |
| Workspace, present only for nonzero workspace length | `.u64` device pointer | At least the scheduled number of elements of the declared width, writable |

The caller validates lengths, element alignment (four or eight bytes), non-null addresses, address bounds and allocation lifetimes. The output and workspace are disjoint from one another and from each input. Read-only inputs can coincide. Synchronize before reading or releasing any overlapping resources. Check launch and synchronization errors before consuming an answer. A failed launch has no published result. There is no dynamic shared-memory argument beyond the launch API's zero byte count. All shared memory is declared statically. The argument area fits 4096 bytes. A single-axis grid covers all tiles and prevents exceeding a separate grid height limit on tall matrices. Each entry specifies the required block shape and rejects excess blocks before any barrier. An undersized launch cannot compute the entire output.

## Matrix products

A block of 32 by 8 threads computes a 16 by 32 rectangle. The grid size is the product of the row count rounded up in groups of 16 and the column count rounded up in groups of 32. Thread `(x,y)` has two independent accumulators for local output coordinates `(y,x)` and `(y+8,x)`. The operands use 3072 (F32) or 6144 (F64) bytes of shared storage. The left tile has 16 by 16 words. The right tile has 16 by 32 words.

During a load, the first and second halves of each warp read two consecutive 16-word segments of the left tile. The same warp reads two 32-word segments of the right tile eight rows apart. Each thread owns one left shared cell and two right shared cells. A barrier precedes all shared reads. For inner position `t`, the two left values are broadcasts within a warp. The right values are adjacent. Each warp writes one adjacent output row segment at a time. A second barrier prevents the next tile from overwriting live data. Even an inactive output lane participates in all barriers. Zero can fill an unused shared slot. Arithmetic for the last incomplete inner tile visits only its live indices.

Unroll each group of 16 contributions with a separate multiplication and addition. Accumulate the two outputs independently in increasing inner-index order. Add the optional broadcast bias after the last contribution. Apply ReLU after the bias. This preserves the original dependency order without materializing either private intermediate. A row, column, scalar or full matrix bias must broadcast to exactly the existing product shape.

## Other operations

Use blocks of 256 threads for copies, elementwise arithmetic, ReLU and reductions, with one logical output per thread. Whole matrices can reuse the linear output index directly. Read a singleton dimension at index zero. Sum each row or column in order, unrolling groups of four with a clipped final group. Column-wise traversal across neighboring outputs reads adjacent words. A single row sum is sequential and can have lower device utilization. Reordering partial sums would change the rounding contract.

Transpose uses a 32 by 32 input tile with a 33-word padded shared stride. A block of 32 by 8 threads loads four groups of rows, synchronizes, then exchanges local row and column coordinates while swapping the tile origins. Both global loads and stores use neighboring columns in each active row. The tile takes 4224 bytes for F32 and 8448 for F64. For F32, the extra shared column makes consecutive transposed accesses reach consecutive banks modulo 32. Edge predicates exclude invalid memory operations and preserve barrier participation.

## Arithmetic and validation

Use `mul.rn.f32`, `add.rn.f32` and `sub.rn.f32` or their `.f64` counterparts. Explicit rounding prohibits contraction of the product and sum. Keep gradual underflow enabled. Ordered comparison with zero followed by a predicated replacement maps both signed zeros and negative inputs to positive zero for ReLU. A NaN remains a NaN until publication. Test the magnitude bits as unsigned integers and publish `0x7fc00000` (F32) or `0x7ff8000000000000` (F64) for every NaN. Identity and transpose apply the same publication rule as arithmetic. All other output words retain their original bits.

[TensorPtx.lean](../proof/TensorPtx.lean) relates the launch geometry, shared addressing, clipped reduction order and published values to the existing tensor models. The floating-point agreement theorem assumes the target implements the strict binary32 operations in [TensorBytes.lean](../proof/TensorBytes.lean). The [binary64 model](binary64.md) covers ordered evaluation and the larger shared and global byte offsets. Buffer validation by the host, faithful instruction selection, PTX assembly, synchronization, driver behavior and hardware execution remain separate obligations. Verify generated units with the assembler and compare full output bytes against ordered CPU evaluation on hardware. Check odd shapes, both singleton dimensions, independent reuse of intermediate results, NaN payloads, signed zero, infinities and subnormals.
