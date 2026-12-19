# Dispatching independent rows in checked procedures

## What a worker may own

The [indexed procedure parser](../src/tenet/indexed/parse.rs) admits only full sweeps over the same row count. Inside a sweep, reads and writes address the current row. Scalar arguments are immutable and row-local bindings end with the loop body. The [native representation](../src/tenet/indexed/native.rs) stores every region for row `i` in a single fixed-width array of unsigned 64-bit slots. Both 32-bit and 64-bit fields occupy one slot. Borrowing a disjoint range of these arrays gives a worker all the cells it needs.

Combine adjacent sweeps into one pass, applying each body in source order on each row. Preserve the order of loads, arithmetic and stores within a body and give each body its own lexical scope. A point command can read or update a different row. Complete all workers before it and start a new group after it. See [indexed memory](indexed-memory.md) for the semantics of the individual operations and the write contract.

For `m` sweeps over `n` rows this grouping reduces row visits from `m*n` to `n` and allows one team per group. It preserves the logical sequence of actions for a row. It can improve locality and permit reuse of a value in a register. Long fused bodies can also increase register pressure. Actual instruction count, memory traffic and elapsed time require measurements.

## Work estimate and dispatch rule

Count one unit per syntactic cell load, binary operation and cell store in a group. Include operations in the right-hand side of a local binding once, without expanding later reads of that local. Constants, reads of scalar arguments and local reads incur no units. This is an estimate for selecting a team. The optimizer may remove or combine operations and the hardware can overlap them.

The parser limits a procedure to 128 steps and an expression to 128 parser nodes. Every cell load comes from an operand and each binary operation creates a distinct right-hand expression. Bounding each category separately by 128 and stores by one gives at most 257 units per action and 32,896 per group. Use 65,536 as a conservative limit for the policy. The checked executable admits at most 1,048,576 cells and every legal row has at least one cell. Multiplying the bounded row count and cost in unsigned 64-bit arithmetic therefore fits even before division.

Use `ROTAS_THREADS` as a positive limit from 1 to 256, consistent with the [kernel CPU runtime](../src/kernel/rotas.rs). Without an override, use the host's [available parallelism](https://doc.rust-lang.org/std/thread/fn.available_parallelism.html), capped at 256 with a fallback of one. An invalid override must fail before publishing output.

* For zero rows, select one caller and no blocks. Return before computing or passing a zero chunk size to a slice iterator.
* For a nonempty group choose `p = min(limit, n, max(1, floor(n*cost / 1500000)))`. A team larger than one requires at least 3,000,000 estimated units and both the row count and the limit must exceed one. The cutoff controls mean estimated work per chosen slot. A short final block can contain less work.
* Use the direct serial loop for one slot. Otherwise let `g = ceil(n / p)` and split the rows with [`chunks_mut(g)`](https://doc.rust-lang.org/std/primitive.slice.html#method.chunks_mut). Block `j` owns the half-open interval from `j*g` to `min((j+1)*g,n)`. There are `q = ceil(n / g)` nonempty blocks, at most `p`. For example, 3,201 rows at 30,000 units per row and a limit of 64 select 64 slots. A grain of 51 gives 63 blocks.
* The caller processes block zero alongside the remaining `q-1` [scoped workers](https://doc.rust-lang.org/std/thread/struct.Builder.html#method.spawn_scoped). Keep mutable ownership in the slices until all workers finish. Collect all started workers, fail on a spawn or join error and keep partial state private. Never retry a partially executed in-place operation against the same store.

Uniform work per row favors a single static range per worker. The [kernel scheduler](threading.md) also supports additional claims for uneven work. Checked sweeps have no variable-length loops, branches or calls inside a row, so a shared queue would add synchronization. The threshold affects timing. The permutation proof needs only a positive limit.

## Choosing the threshold

The initial policy allocated a slot per 262,144 units. On a Linux x86-64 Intel Xeon Platinum 8488C the simple XOR in [light.sator](../benchmarks/checked/light.sator) took longer with two workers than with one at 262,143 rows. The single-pass cost is three units per row. At the full 1,048,576 rows two workers won. For [mixed.sator](../benchmarks/checked/mixed.sator) the two fused groups cost 19 and 18 units per row, respectively. The first clear improvement appeared at 262,143 rows with three workers. At 131,071 rows a single worker had the lowest median.

Use 1,500,000 units per slot to keep the small cases local, assign two slots to the largest single-column XOR and three slots to each mixed group at 262,143 rows when the limit permits. This estimate errs on the serial side for the nested record shift. The instruction sequence, memory traffic and cost of thread creation will vary by machine. The [measurements](../benchmarks/checked/README.md) separate update time from process latency.

## Verification boundary

[IndexedDispatch.lean](../proof/IndexedDispatch.lean) uses the existing [range proofs](../proof/Threading.lean) to describe coverage, clipped lengths, disjointness, exclusive ends, bounded arithmetic, the serial path and the caller's share. Any permutation of complete blocks visits exactly the original rows. The model assumes the stated parser limits, a validated worker limit, correct slice ownership and successful worker completion. The execution proof can use the resulting permutation independently of the cost estimate. These claims leave Rust code generation, OS scheduling, the actual overhead of a thread and measured throughput to separate checks.

## Measurement options

Use the Linux affinity, topology, binary hashes, timing and output checks from [the checked benchmark runner](../benchmarks/checked/run.py). For each workload compare serial unfused, serial fused, parallel unfused and parallel fused versions with identical input bytes, compiler flags and target ISA. Pin one caller or four distinct physical cores. Record requested slots and actual blocks, the row count, slots per row, estimated cost and group boundaries. Rotate the four versions across three seeds as in the existing runner. Keep two warmup rounds and all twelve measured samples separately. Report the median, range and paired ratios. Include one-column operations, 32-bit and 64-bit wrapping arithmetic, [the nested record shift](../examples/shift.sator), repeated sweeps, an intervening point command, short tails and inputs on both sides of the policy cutoff. Compare every output cell against a serial oracle including unchanged fields.

Measure whole-process latency with parsing and formatting separately from the compute region. For compute timing, use a harness around the generated procedure with already initialized input, include thread creation and joins, and consume the result outside the timer. Reinitialize an identical store for each sample. Keep compilation and proof checking outside both intervals. Report nanoseconds per row and rows per second for the same operation, with total time for an empty input. Do not infer hardware memory bandwidth from the syntactic cost. Timing comparisons need the host model, compiler version and machine load context.

The executable accepts vectors as decimal command-line arguments or [binary records](indexed-bytes.md) over standard input. The [Linux argument limits](https://man7.org/linux/man-pages/man2/execve.2.html) and the [Windows process command-line limit](https://learn.microsoft.com/en-us/windows/win32/api/processthreadsapi/nf-processthreadsapi-createprocessw) can prevent large vectors from reaching the procedure. An in-memory measurement can cover the full checked range. Record which sizes can also be launched through the ordinary command interface.
