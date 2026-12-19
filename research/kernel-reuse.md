# Reusing CPU map storage

A loop that generates a fresh array of words, consumes it and drops it can force the allocator to repeatedly obtain the same amount of memory. A parallel map also initializes the destination before spawning workers. A stream of 16,777,216 words occupies 64 MiB. Repeating that allocation 128 times accounts for 8 GiB of requested storage over the run. The physical traffic depends on demand paging, zero pages and allocator policy. Measure page faults, elapsed time and peak memory independently.

## Ownership rule

The [CPU emitter](../src/kernel/rust.rs) considers the first directly declared `par_map` of `U32` in each counted or conditional loop. It requires a binding whose vector remains owned by that iteration. [Kernel ownership checks](kernel-hir.md) prevent a slice from escaping a call. Reads, checked element writes and bounded reborrows are compatible with reuse. Whole-vector reassignment, swapping the binding, early returns and loop-control exits disable reuse for the loop, even when nested. Other maps, reductions and array-valued workers keep their original lowering. Each eligible loop owns a private slot. No slot can outlive the loop, become a function result, or make scratch available to another invocation.

Acquire the previous vector with [`mem::take`](https://doc.rust-lang.org/std/mem/fn.take.html) only after evaluating the count and captures exactly once in source order. Drop the prior allocation on a size mismatch before requesting a fresh vector. An exact-size hit holds valid initialized words throughout. Each iteration writes every element with a new computed word. No lane receives the prior value or an input alias for the destination. Serial writes visit indices in order. Parallel writes split the slice with [`chunks_mut`](https://doc.rust-lang.org/std/primitive.slice.html#method.chunks_mut) and wait for all [scoped threads](https://doc.rust-lang.org/std/thread/fn.scope.html) before publishing it. A checked operation that fails cannot publish the partial vector. Concurrent failures still have scheduler-dependent reporting order.

## Retention and measurement

At the end of each successful iteration the [runtime](../src/kernel/rotas.rs) charges the actual [vector capacity](https://doc.rust-lang.org/std/vec/struct.Vec.html#method.capacity), including unused words. Capacities below 16,384 words remain transient. All idle retained payloads together can hold up to 16,777,216 words. A single [atomic compare-and-exchange](https://doc.rust-lang.org/std/sync/atomic/struct.AtomicUsize.html#method.compare_exchange) can decline a contested reservation. Relaxed ordering suffices for the capacity counter as no payload crosses this synchronization point. Taking the vector or dropping its owner returns that charge. Active arrays, the allocator's own overhead and thread stacks are outside the idle payload budget. This policy can increase resident memory between successive calls. The cap supplies neither a process memory limit nor an erasure guarantee.

Lean 4.36.0 checked [11 results](../proof/KernelReuse.lean) on independence from every previous word, unchanged capture effects and checked failures, exact ordered assembly after parallel writes, owner stability and aggregate retention bounds. The model assumes that the operations classified by the emitter account for every possible transfer and that the worker scheduler supplies a complete partition. It also assumes successful allocations. Correct translation of scopes, Rust's exclusive access checks, the standard library and atomic execution remain trusted. Tests exercise size mismatches, zero counts, uneven partitions, mutation, nested loops, control exits, panic during a parallel fill and release on drop.

## Two-pass histogram

On Linux x86-64 with an Intel Xeon Platinum 8488C, each process ran 128 rounds. Each round generated 16,777,216 keys, counted them in 2,048 independent blocks and combined 256 bin totals in order. The only retained buffer was the key stream. Both versions used rustc 1.100.0 with `-O -Ccodegen-units=1`. The single worker used CPU 0. Four workers used CPUs 0–3. One warm-up for each version preceded five paired measurements per configuration with the execution order reversed after each pair. Every process printed the same expected checksum. Times include launch and shutdown. GNU time supplied peak resident memory and page faults.

| Workers | Stream allocation | Median seconds | Range in seconds | Median minor faults | Median peak KiB |
|---:|---|---:|---:|---:|---:|
| 1 | Fresh | 6.558 | 6.534–6.624 | 2,159,962 | 69,556 |
| 1 | Reused | 3.428 | 3.370–3.556 | 79,066 | 69,600 |
| 4 | Fresh | 2.861 | 2.833–2.887 | 2,140,207 | 69,968 |
| 4 | Reused | 1.349 | 1.250–2.197 | 59,327 | 70,308 |

All 24 runs reported zero major page faults. The reduction in minor faults is consistent with retaining the same physical pages across rounds. Peak resident memory increased slightly. The shared host showed substantial variation in the four-worker runs. These measurements apply to this workload and placement.
