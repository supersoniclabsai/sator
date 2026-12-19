# Initializing interaction slots on first use

A request can reach a small fraction of its configured node limit. The dynamic reducer reserves one arena for nodes and one for pending pairs. The usual limit of 8,192 nodes therefore used to initialize 16,384 empty slots and 16,384 vacancy indices before the first interaction. The work scales with the configured limit even for short reductions. Destruction of a vector of cells with payload destructors can also inspect every initialized entry.

## Reservation and initialization

Keep the two reservations per arena. A call to [`Vec::try_reserve_exact`](https://doc.rust-lang.org/std/vec/struct.Vec.html#method.try_reserve_exact) requests the full capacity up front and can fail. The allocator may provide extra capacity. Check the caller's byte limit before reservation and check the resulting capacities again. Record the requested logical capacity independently. Never offer an extra slot solely because the allocator returned a larger allocation.

A Rust [vector](https://doc.rust-lang.org/std/vec/struct.Vec.html#guarantees) keeps a contiguous initialized prefix. Its length tells the owner which elements can be read or dropped. The remaining reserved storage contains no readable slots. A successful first insertion appends a complete initialized slot with generation zero and the new payload. No code can inspect an uninitialized element. Use ordinary safe `push`, `pop` and indexed access. Both vectors retain their allocations for the life of the arena.

Let C be the declared capacity, H the length of the initialized prefix, F the stack of previously released vacancies and R the number of permanently retired indices. The remaining capacity is **|F| + (C − H)**. The live count is **H − |F| − R**. The suffix from H up to C is logically empty with generation zero. The vacancy order from the [region model](../proof/Region.lean) is the stack in pop order followed by this ascending suffix. This representation compresses the untouched part of the stack into two lengths. A new arena starts with H = 0 and F empty.

* If the stack has an item, use its top index with the generation recorded in that slot. Otherwise append at H if H < C. Exhaustion requires both an empty stack and H = C.
* A release increments a nonterminal generation and pushes its index onto the stack. A release at the maximum generation retires its index permanently. A retired slot still belongs to the initialized prefix. The prefix never shrinks during the request.
* A lookup checks the arena identity first, then uses the initialized prefix to check the index before examining generation and occupancy. Every index in the untouched suffix yields the same stale-handle result as an explicit empty cell.
* Replacement validates both distinct handles before mutation. If both generations are terminal and there are no vacancies, return the unused result with no change to either input. If the stack is empty and the suffix is nonempty, the first untouched index is available even when both old slots retire. Otherwise the most recently reusable index wins. No destructor or allocation is needed between removal and installation.

C and R fit in 32 bits because the largest accepted capacity is 2³² − 1. A successful insertion at H has H < C, so even the last valid index is distinct from the queue's private sentinel. A retirement requires a live slot and hence R < C before increment. Charging actual reserved capacities, including the vacancy vector, remains necessary even if the arena is empty. No shorter lifetime or extra lending authority follows from the compressed representation.

## Cost and verification

The owner can avoid initializing both vectors at construction. Dropping an arena with payload destructors visits only its initialized prefix. A workload that fills the arena still initializes every slot. The first insertion at each new index can incur page faults, and steady-state churn now has an extra choice between reuse and appending. Measure setup, reuse, contraction and cancellation separately.

The [Linux overcommit documentation](https://docs.kernel.org/mm/overcommit-accounting.html) explains why address-space reservation alone does not determine physical availability. Record backing bytes, peak resident memory and page faults separately. Successful reservation does not promise immunity to memory pressure, clearing of released bytes or constant-time page commitment. The design retains [explicit region destruction](ownership.md), local checked mutation and deterministic ownership without a tracing collector.

[LazyArena.lean](../proof/LazyArena.lean) proves that expanding the compressed vacancy order yields the original [region](../proof/Region.lean) on creation, insertion, reuse and retirement. The 19 audited results include exact lookup, exhaustion, counters, the contraction guard and replacement when both input generations are terminal. They depend on the existing [worklist accounting](../proof/Worklist.lean) and the generation protocol. The refinement uses mathematical storage and assumes the implementation preserves the correspondence between lengths and vector contents. It does not verify machine code, Rust's allocator or a particular OS commitment policy.

[Rust tests](../src/arena/tests.rs) compare the whole compressed order against an explicit stack after each of 16,384 insertion or removal attempts. Another test compares the pending queue against a FIFO through 25,000 edits. Tests construct the final generations only after a real insertion and check the three terminal outcomes of replacement, covering rejection, a previously released slot and a newly initialized slot. Eleven arena tests passed in both debug and optimized builds on Linux x86-64. Fourteen dynamic reduction tests also passed, including standalone execution and budget exhaustion. Type checking covered `wasm32-unknown-unknown` and `x86_64-pc-windows-gnu`.

## Storage measurements

On an Intel Xeon Platinum 8488C, build both versions with rustc 1.100.0, Rust 2021, optimization level 3, one code generation unit and unsafe code forbidden. Pin each timed process to logical CPU 1. Each cycle creates an arena of 32-byte inline values and a queue with pairs of handles at the same capacity. For every entry, insert one value and enqueue its handle twice in a single record. Pop each record, remove its value, check remaining capacity and include the payload in the checksum. Drop both containers before starting the next cycle. This isolates storage costs. The graph reducer performs additional work and owns larger records.

For each input, one warmup per version precedes seven alternating pairs of measured processes. Time the operations inside the process and divide by the number of cycles. Report the median process average in microseconds. GNU time supplies median peak resident memory in KiB and median minor faults per process. The 80 checksums, including warmups, matched an independent calculation. No process reported major faults.

| Capacity | Used | Cycles | Eager µs | First use µs | Eager KiB | First use KiB | Eager faults | First use faults |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8,192 | 0 | 256 | 320.72 | 11.72 | 2,996 | 1,988 | 49,290 | 1,112 |
| 8,192 | 16 | 256 | 314.94 | 14.68 | 2,992 | 1,984 | 49,291 | 1,369 |
| 8,192 | 8,192 | 32 | 486.28 | 479.94 | 2,960 | 2,992 | 6,282 | 6,282 |
| 65,536 | 16 | 40 | 3,074.58 | 18.40 | 9,256 | 2,000 | 70,557 | 288 |
| 65,536 | 65,536 | 8 | 4,200.19 | 4,096.91 | 9,264 | 9,288 | 14,236 | 14,236 |

The two backing allocations per container still reserve a combined 917,504 bytes at capacity 8,192 and 7,340,032 bytes at capacity 65,536. On this target the arena header stayed at 64 bytes and the queue header at 72 bytes. Most of the measured advantage occurs at low occupancy. At full occupancy, both versions touch the same number of pages in these trials.

The [steady-state benchmark](../tools/measure_arena.rs) measures repeated reuse at capacity 2,048 and a two-slot contraction. For each version, pool 15 measured samples from each of three interleaved runs. Each sample has 384 batches of 2,048 records. Initialization and drop are measured separately over 256 empty queues per sample.

| Operation | Eager median ns | First use median ns |
| --- | ---: | ---: |
| Insert and remove inline value | 19.84 | 20.02 |
| Insert and remove boxed value | 33.16 | 34.52 |
| Insert and contract pair | 25.62 | 22.44 |
| Enqueue and cancel or dispatch | 24.94 | 26.43 |
| Construct empty queue | 2,778.34 | 116.21 |
| Drop empty queue | 87.06 | 85.99 |

An initial implementation exposed an extra out-of-line insertion call in the contraction loop. A separate four-way experiment varied the inlining hint. The median of four run medians for insertion followed by contraction was 30.79 ns without a hint, 18.88 ns with `#[inline]` and 18.94 ns with forced inlining. The earlier eager build measured 19.35 ns in that control. The implementation keeps the ordinary hint. The queue churn median increased about 6% in the final run, and some individual samples on this shared host were much slower. The evidence supports delaying initialization for sparse requests. It gives no universal advantage for a continuously full queue.
