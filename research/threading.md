# CPU work distribution and independent lanes

A four-worker run can expose both uneven task costs and a slow inner loop. Divide a one-worker median by the corresponding four-worker median on the same host. An earlier Linux x86-64 run gave 3.91× on a floating-point integrator and 3.95× on a relaxation stencil. A line scanner reached 2.36×, a two-pass histogram 2.57× and a ray tracer 3.11×. These ratios depend on scheduling and machine load. They suggest testing both the distribution of jobs and the generated code within a job.

## Dispatch choices

A single static range per thread minimizes synchronization and has good locality. Its last worker may be stuck with a slow range while others are idle. Multiple contiguous ranges per worker allow idle threads to claim work as it becomes available. The [OpenMP scheduling rules](https://www.openmp.org/spec-html/5.1/openmpsu48.html) describe both tradeoffs. Small ranges improve balance but increase synchronization and can put adjacent writes on the same cache line. The [oneTBB discussion of chunk sizes](https://uxlfoundation.github.io/oneTBB/main/tbb_userguide/Controlling_Chunking_os.html) motivates timing several grains.

Use a bounded number of [scoped threads](https://doc.rust-lang.org/std/thread/fn.scope.html), counting the caller as a worker. Suppress nested teams while executing a worker body, restoring caller state even on panic. A mutable slice can be split into disjoint [chunks](https://doc.rust-lang.org/std/primitive.slice.html#method.chunks_mut) and dispensed by a short critical section. Release the lock before evaluating any lane. A reduction can claim a chunk number instead, accumulate locally, then combine totals modulo 2³². Every lane sees its original index. A map publishes results in index order when all workers finish. Successful scheduling cannot alter a lane's operation order. Output stays unpublished on failure. If several concurrent lanes fail, the runtime cannot promise a particular diagnostic order.

Preserve the direct one-worker loop. For small jobs, account for each worker's cost. Four lanes can each allocate large buffers or run a deep search. Use the serial cutoff only for workers with a small bounded body. Calls through cycles or a path that exceeds the analysis budget cannot establish a cheap bound. Captures and the trip count must still be evaluated once before dispatch.

The [CPU runtime](../src/kernel/rotas.rs) accepts a limit of 1 to 256 workers. Zero jobs, a single job and calls inside a parallel worker take the local path. For short straight-line computations use at most one worker per 16,384 lanes, with at least one worker. Other computations can use up to the job count. The caller executes alongside at most the selected team size minus one scoped threads.

For a parallel dispatch with `n` jobs and `p` workers, target `q = p` ranges for cheap workers and `q = 32p` otherwise. Compute the width `g = ceil(n / q)`. A claim `j` owns indices from `jg` through `min((j+1)g,n) - 1`. There are `ceil(n / g) ≤ q` nonempty ranges. A worker exits on the first empty claim. At most 8,448 claims can reach the reduction counter even when every worker finishes with such a claim. A range start fits the original index width and the end uses saturating addition before clipping to the job count. The counter only orders claims. Scoped joins publish the writes.

To test this grain choice, vary only the target number of ranges. Include regular and skewed recurrences with both small and large job counts, and repeated small dispatches. A single range per worker can suffer long stalls on skewed inputs. Many ranges can introduce extra handoffs and disturb locality. The shape of a single regular benchmark gives limited evidence about future inputs.

## Within a worker

Inspect machine code at the default target first. On an Intel Xeon Platinum 8488C using rustc 1.100.0, the floating-point integrator's repeated step contained both scalar and packed square roots, shuffles between coordinate registers and stack spills. The stencil performed four separate bounds checks inside each in-place update.

Two compiler transformations address these patterns.

* Group four neighboring independent lanes of a pure recurrence. Each state has its own variables, the same number of iterations and a total, straight-line step. This lets the [LLVM vectorizer](https://llvm.org/docs/Vectorizers.html) pack the same operation from several lanes, with no change to arithmetic inside a lane. Exclude arrays, checked integer division, indirect state, varying loop bounds and potentially failing calls. Preserve all scalar operations including explicit float rounding. Use the original scalar function for a short tail.
* Recover the exact range of guarded neighbors in a counted sweep over a power-of-two rectangle. A boundary cell stays in place when the requested neighbor is missing. For other cells the step is either one column or one row. The resulting index is already in the rectangle. Expressing the proven range by a mask can make redundant range checks visible to the host compiler. Splitting a sweep into boundary and interior ranges must preserve the exact visiting order, since a later read can observe a preceding write. Keep Rust's safe indexing even after a range proof. Reject a match when a guard binding has changed.

The [lane analysis](../src/kernel/rust/lanes.rs) budgets 2,048 expression nodes counting repeated expansions of each called helper and stops at depth 64. Cheap workers have no loops and at most 128 expanded nodes. Packing requires a single counted loop, at least 64 expanded nodes, scalar parameters and common bounds from constants or unchanged captures. Helper clones request inlining only along the packed path. The original scalar functions handle the tail. A reduction and a map using [retained storage](kernel-reuse.md) keep their scalar worker bodies.

The [row transformation](../src/kernel/rust/bounds.rs) matches six fresh bindings for column, row and four neighbors. It requires a complete rectangle with a power-of-two area and width, at least two rows and at least four columns. A straight-line suffix of up to 32 statements is replicated for the first, middle and final columns. Applying masks alone in an exploratory single-worker run changed 5.66 seconds to 5.58 seconds. Row splitting with hoisted vertical bases reached 3.68 seconds.

## What is checked

[Threading.lean](../proof/Threading.lean) proves team bounds, the minimum work per thread for short jobs, capped claims, exact partition coverage, disjoint writes, ordered map assembly and permutation invariance of a wrapping 32-bit sum. It also proves that four independent recurrences and a tail return the ordered scalar results, and that splitting a rectangular loop preserves visiting order and neighbor coordinates. The scheduling model assumes an exclusive claim operation and completed successful workers. It gives no fairness or speed bound. A failed worker prevents publication in the model.

These proofs rely on correct recognition of the source pattern, independent lane state, identical arithmetic for each ordered step, in-bounds allocation and the synchronization guarantees of Rust. The Lean statements concern the model. They do not certify the Rust compiler, assembly or hardware. [Compiler and runtime tests](../src/kernel/rust/thread_tests.rs) check output bits, exact-once execution, nested calls, empty input, all tail lengths, rejection of unsafe patterns, mutation order and an out-of-bounds failure. A second set of tests covers failed reuse and indexing order.

## Measurements

On Linux x86-64 with the processor and compiler above, build two copies of the compiler with the same input sources, one with the previous CPU emitter and runtime. The baseline already reuses eligible word buffers. It assigns one contiguous range to each spawned thread and the caller waits. Both emit standalone optimized kernels at the default ISA using Rust 2021, `-O` and one code generation unit. Process timings include launch, computation and output. Set `ROTAS_THREADS` to 1 on logical CPU 0 or 4 on logical CPUs 0 through 3. Alternate the two versions, compare output bytes against the workload's expected result and exclude compilation from timing.

The table shows seconds before the separate [tiling pass](kernel-tiles.md) for immutable streams. Each four-worker value is the median of three runs. The first three one-worker rows have three runs each. Remaining one-worker values are single controls. No warmup was discarded for this table. All 76 invocations matched the expected decimal output and line ending. The machine was shared. Small differences are inconclusive.

| Workload | Previous 1 | Current 1 | Previous 4 | Current 4 |
| --- | ---: | ---: | ---: | ---: |
| N-body integration | 9.956 | 3.809 | 2.499 | 0.959 |
| Terrain relaxation | 5.647 | 3.687 | 1.424 | 0.931 |
| Merkle tree | 8.189 | 5.437 | 2.282 | 1.434 |
| Histogram | 3.500 | 3.229 | 2.232 | 1.966 |
| K-means | 4.720 | 4.589 | 1.165 | 1.224 |
| Lexer | 1.806 | 1.807 | 0.458 | 0.460 |
| Ray tracing | 8.270 | 8.247 | 2.081 | 2.092 |
| Bitonic tree | 1.540 | 1.546 | 0.423 | 0.400 |

The first two rows already scaled well across four workers. Most of their improvement appears at one worker. In these builds the optimized N-body assembly contained seven packed square-root instructions and no scalar square-root or fused multiply-add instructions. The optimized terrain assembly had no call to the Rust bounds-failure handler. A short buffer in the separate test still fails before producing any output.

K-means was about 5% slower at four workers. In a second experiment on the 64 independent restarts, vary the target ranges per worker while keeping the same generated computation. After one warmup per configuration, five rotating-order samples gave medians of 1.190, 1.206, 1.288 and 1.276 seconds at 1, 4, 16 and 32 ranges per worker, respectively. The previous runtime measured 1.217 seconds in this experiment. Individual runs spanned 1.143 to 1.536 seconds. The evidence favors a coarser partition on this input and motivates checking additional shapes.

### Isolating the scheduler

A separate program runs 1,024 rounds of a short word map and wrapping sum of 128 lanes, followed each time by a serial checksum. At four configured workers the previous median of 180.58 ms fell to 1.94 ms by running the short dispatches locally. At one worker the medians were 2.00 and 1.96 ms. Another program runs a map and a sum over 131,072 lanes. The first quarter runs 4,096 rounds of a 32-bit xorshift and the remaining lanes run 16. The four-worker median fell from 500.12 to 128.03 ms, with one-worker medians of 513.85 and 502.07 ms. These are process times with one warmup and five alternating measured samples per configuration.

To separate skew from job count, run the same xorshift recurrence as a map with an ordered checksum and separately as a wrapping sum. Distribute about 67 million iterations uniformly or concentrate the work in one quarter of the lanes. Compare the previous implementation and partitions targeting 1, 4 and 32 ranges per worker, with four workers. Exclude one warmup and rotate order across six samples. Every result matched a serial control. The table compares the previous and current runtimes in median milliseconds.

| Distribution | Jobs | Previous map | Current map | Previous sum | Current sum |
| --- | ---: | ---: | ---: | ---: | ---: |
| Uniform | 32 | 33.24 | 33.30 | 33.40 | 33.46 |
| Uniform | 61 | 33.26 | 33.01 | 33.55 | 33.13 |
| Uniform | 64 | 33.20 | 33.18 | 33.07 | 33.29 |
| Uniform | 65,536 | 33.00 | 33.12 | 32.92 | 33.01 |
| Heavy first quarter | 64 | 126.66 | 33.29 | 126.77 | 46.51 |
| Heavy first quarter | 65,536 | 126.52 | 33.24 | 126.67 | 33.92 |
| Heavy third quarter | 4,099 | 126.92 | 34.36 | 127.00 | 34.30 |
| Scattered heavy lanes | 8,193 | 33.69 | 33.89 | 33.14 | 33.47 |

The clustered inputs benefit from dynamic claims. At uniform cost the differences between the two runtimes were within 1.3% in these controls. A static rule based on the number of lanes alone would penalize the heavy first quarter of 64 jobs. Keep the general partition policy and monitor regular long-running jobs separately. The worker cutoff and range count remain heuristics for this implementation.

## Independent prefixes inside a worker

Dispatch overhead depends on how often a program opens a team. An earlier one-worker measurement of 256 pairs of short affine maps and sums over 65,536 lanes took 30.12 ms. Four workers took 61.18 ms. A short loop of arithmetic has little work to amortize a team. For longer programs measured separately, a single top-level team often dominates the entire process. Changing the creation policy cannot shorten a long sequence of operations inside a single worker.

For example, an exhaustive cellular automaton and a fixed-point escape-time renderer both assign a block of many independent inputs to each worker. In each case the assembly generated on x86-64 contained scalar shifts in the inner recurrence and no packed 32-bit shifts. Each input's final value feeds an accumulator, a check or a lookup that must remain ordered. Whole-worker packing currently declines these loops.

The [LLVM vectorization documentation](https://llvm.org/docs/Vectorizers.html) explains dependence, vectorization of straight-line code and scalar tails. [Loop distribution](https://llvm.org/docs/TransformMetadata.html#loop-distribution) separates statements to expose independent computation. A local alternative splits each group of four source iterations into two phases. First compute a total, independent prefix for each index, maintaining distinct private recurrence state. Then carry out the four suffixes in index order with the original local values and shared accumulator. A suffix may branch or fail an ordinary checked operation. It never observes later prefix results. A failed suffix must prevent subsequent suffixes and the tail from committing. A checked operation can only move into the independent phase when its success is guaranteed.

Require a common inner iteration interval from constants or unchanged captures. Reject mutable prefix inputs, array accesses, calls with potential failure, unknown loops and transfers of control between iterations. Extending a constant divisor check requires a positive unsigned literal. Preserve evaluation order of the outer bounds and handle reversed intervals as empty. Remainders of one to three elements use the scalar prefix and suffix. Bound the number of local values, expanded helper work, amount of emitted code and private live state independently of the input count. The number of threads, mutable output owners, checked accesses and input operations must stay unchanged on successful runs.

Test first on generated code with unchanged inputs. Include both map and reduction consumers, nonzero starts, reverse bounds, final indices close to the 32-bit maximum, checked errors and mutations of captured state. Check that every scalar result bit and the first checked error agree. Inspect the generated assembly and measure both one and four workers before retaining the transformation.

### Limits on speculative work

Budget the extra generated bytes separately from the original translation unit. An optional body replacement charges the positive difference between its new and old lengths. A shorter body consumes zero budget. Reject a replacement if the charge exceeds the remainder, so the total growth can never exceed either the initial headroom or the extra allowance. A source that already fills the allowance keeps its scalar bodies. This limits output growth even if many functions independently meet the shape requirement.

A failed suffix in a full group can leave at most three later prefix computations unused. The inner count can be large even when the outer length is small. Requiring the same inner bounds for all four lanes ensures the extra work is limited to three iterations of the outer loop with the same inner count as the failing iteration. There is no speculative work beyond the current group. The scalar tail runs one input at a time.

### Selection and validation

The [CPU emitter](../src/kernel/rust/dispatch.rs) considers functions used by `par_map` or `par_sum` that lack whole-worker packing. It replaces the function body once. All callers keep the scalar signature. A single direct outer loop initializes fresh scalars, runs a directly nested counted recurrence and performs ordered updates to local accumulators. Straight-line scalar helpers may appear in the step. An input index may affect the step, but each inner bound must be a constant or an unchanged parameter. Array operations, additional loops, recursion and writes to parameters prevent the transformation. The current independent phase rejects all unsigned division and remainder. The ordered phase retains both with their original checks.

The limits are 16 scalar parameters, 16 outer bindings and a combined 32 statements in the initialization and inner step. Four lanes therefore need at most 128 direct scalar bindings for those statements. This count excludes counters, helpers and host compiler temporaries. The analysis requires at least 12 expanded expression nodes in the step, or 8 when a step updates a private binary32 value. It permits at most 1,024 for the whole worker, counting each helper occurrence and stopping at depth 64. A candidate's original body must fit 16 KiB. Across one translation unit the pass can add at most 1 MiB, and only within the headroom below 16 MiB. Each limit falls back to scalar execution.

[Dispatch.lean](../proof/Dispatch.lean) proves coverage in order, representable group and tail indices, equality of each private recurrence with its scalar step sequence, ordered state and first checked error within a worker. It also proves bounds on unused prefix work and the accounting for generated source growth. Its assumptions are an independent total prefix and identical per-input operations. Matching those conditions to source programs remains a compiler responsibility. The transformation allocates no new heap buffers, creates no additional workers and preserves the existing rules for concurrent failures.

[Dedicated tests](../src/kernel/rust/dispatch_tests.rs) compare map entries with an independent scalar function and check a wrapping sum. They compile a standalone executable with overflow checks enabled, exercise reversed and maximal bounds, every tail length, zero inner iterations and checked failures, and reject state dependencies. A module with many eligible workers checks that the expansion budget leaves later bodies intact.

### Measurements for nested loops

An exploratory version also expanded a loop hidden inside a helper in the escape-time renderer. Its four-worker median rose from 0.513 to 0.719 seconds across three runs, even though the result matched. That version was discarded. The retained rule requires the direct loop structure above. Of 17 pre-existing inputs, one cellular automaton changed the generated Rust. The other 16 translation units matched their previous bytes.

For an independent check, add two controlled workloads with the same loop structure but different scalar operations. The first reduces 131,072 jobs by wrapping addition. Each job rotates, adds and XORs words for 64 steps on 63 inputs and folds each result into an ordered hash. The second maps 65,536 jobs to pairs of words. Each job updates a single-precision position and velocity for 64 steps on 65 inputs, counts positive velocities and hashes the result bits. The automaton maps 262,144 jobs of 64 boards each through 32 generations and classifies their final states.

Use the host and affinity above, Rust 2021 with `-O -Ccodegen-units=1 -Cstrip=symbols`, no target-specific features and simultaneous assembly and executable output. Alternate old and new executables for six pairs at each thread count. Exclude the first pair as warmup. Compare decimal outputs including the line ending on all 72 invocations. The following values are median wall seconds over the five remaining pairs. They include launch, affinity setup and process measurement with GNU Time.

| Workload | Previous 1 | Grouped 1 | Previous 4 | Grouped 4 | Output |
| --- | ---: | ---: | ---: | ---: | ---: |
| Cellular automaton | 3.789 | 1.208 | 0.945 | 0.303 | 2016151040 |
| Integer recurrence | 0.571 | 0.352 | 0.139 | 0.075 | 1622716060 |
| F32 oscillator | 1.470 | 0.426 | 0.379 | 0.113 | 3257562112 |

All output checks passed. The grouped automaton assembly added 13 packed 32-bit shifts, and the oscillator added 11 packed multiplies and six packed adds. The integer recurrence improved without observable packed shifts. These changes improve local execution even at one worker. Four-worker median peak resident sizes were 5,844 and 5,860 KiB for the automaton, 1,968 and 2,004 KiB for the integer recurrence, and 2,260 and 2,220 KiB for the oscillator. The small resident size differences and the timing on a shared host do not establish a memory saving or a speed guarantee on other targets.

### Short floating-point steps

A loop-carried binary32 dependency can cost several cycles with very few syntax nodes. A damped spring updating velocity and position contains just ten. The spring in the [CPU benchmarks](../benchmarks/README.md) motivated the following refinement.

Limit the lower threshold to assignments of a binary32 value to private loop state. An unrelated floating-point input or a temporary calculation is insufficient. Keep the existing dependency, resource and exception checks on both paths. Never reassociate operations, merge multiplies with adds or reorder the checked suffix. The threshold is empirical. The semantics of that choice can be proved independently for all cost estimates and both schedules.
