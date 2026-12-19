# Reclaiming interaction nets without a tracing collector

## Question and scope

Given a fixed memory budget, can a worker rewrite an active pair, release its inputs and queue the next pair without searching the heap? This requires three distinct guarantees. The worker needs authority to consume the inputs, enough reserved storage for the result and a way to reject any delayed reference to a consumed node. The mathematical net describes the first part only through its interface. An implementation must also represent ownership of external buffers, queued work, dangling endpoints, failures and cancellation.

The design chooses deterministic destruction. A worker owns a region. A slot within the region owns its payload. Wires and queued references name slots without extending their lifetimes. Destruction follows explicit consumption or region shutdown. There is no tracing collector, moving compaction or runtime-wide reachability pause in this design. A large destructor, a region teardown, an allocator call or device synchronization can still take substantial time. Hard real-time bounds require further analysis.

## Results that inform the choices

* [Hassan, Mackie and Sato, sections 4–5](https://arxiv.org/abs/1505.07164) describe compiling interactions to memory operations and reusing storage from the active pair. Their calculus separates interface preservation from concrete pointer updates. Count eliminated reads, writes and allocations per rule. An asynchronous implementation needs additional lifetime and synchronization conditions.
* [Bonwick's slab allocator](https://www.usenix.org/legacy/publications/library/proceedings/bos94/full_papers/bonwick.a) exploits repeated allocations of the same object type. [Mimalloc](https://www.microsoft.com/en-us/research/uploads/prod/2019/06/mimalloc-tr-v1.pdf) studies sharding free lists by page and separating local and remote frees. Use a typed slab per payload family and a free stack near its owner. The extra synchronization and retained memory of a global reserve must justify their cost on mixed workloads.
* [MLKit and ReML](https://elsman.com/mlkit/) show how regions and effects connect scope and reclamation. A short request or a compiler pass gives a natural lifetime. A single bump region may retain every temporary until the last consumer exits. Keep the region as the owner while recycling its high-turnover fixed-size slots.
* [Counting Immutable Beans](https://arxiv.org/abs/1908.05647) studies borrow inference and reuse with reference counts. [Perceus](https://www.microsoft.com/en-us/research/uploads/prod/2020/11/perceus-tr-v1.pdf) explores precise decrements and reuse under functional semantics. A checkout with a unique owner can often skip counters. An eraser still has to release owned resources. This design keeps copyable scalars unboxed and places shared read-only storage behind a separate boundary.
* [Futhark's uniqueness types](https://futhark-lang.org/publications/pldi17.pdf) permit in-place array updates when other aliases cannot observe the old storage. A tensor may have many views. Even if its descriptor is unique, the underlying bytes can still overlap another view. Include every such view and outstanding device operation in the ownership proof.
* [Generational indices](https://docs.rs/generational-arena/latest/generational_arena/) distinguish an old occupant from a later one. [Slot map versioning](https://docs.rs/slotmap/latest/slotmap/) documents the finite-counter wraparound tradeoff. Prefer rejecting a future allocation at exhaustion to accepting a stale handle. Also distinguish the owning arena, including after an old region has been destroyed.

## Cost model and layout

| Storage | Reclamation point | Main cost | Appropriate lifetime |
| --- | --- | --- | --- |
| Register, local or fixed wire | Last use or plan exit | Live range, spills and unused plan capacity | Pure scheduled scalar computation |
| Bump allocation | Region exit | Retention until the region ends | Compiler scratch or short request |
| Fixed-size slab | Explicit consumption | Generation field, occupancy and vacancy tracking | Dynamic actors, continuations and active pairs |
| Size classes | Explicit consumption | Internal fragmentation, partially used slabs and synchronization | Measured heterogeneity in arity or payload size |
| Shared immutable buffer | Last checked user and completion event | Count updates or explicit join, possible retention | Read-only weights, constants and views |

A scalar plan knows every destination in advance. It can move each value out of its wire and store a fan as a contiguous interval. If identifiers cannot escape or be recycled, charging that path for dynamic identity and per-wire reference counts is unnecessary. Native scheduling can eliminate even more storage under the same proof of value preservation.

A dynamic slot has a generation and a discriminated state containing at most one live payload. A separate stack of 32-bit indices holds reusable vacancies. Reserve both vectors before dispatch. Let C be capacity, L occupied slots, F reusable vacancies and R retired slots. Require **C = L + F + R**. A release makes exactly one new vacancy or permanently retires a generation at its maximum. The free stack contains each reusable index exactly once. Therefore it has room for the next release of a live slot.

With slot size S, main vector capacity N and free vector capacity M, the backing bytes are **N × S + M × 4**. Use actual vector capacities and target type layouts. Include the queue's links as part of its slot. Account separately for the region struct, allocator metadata, pages actually resident, thread stacks, executable code, payload-owned allocations and external buffers. A reserved virtual mapping can be much larger than the resident set. A bound on slot count cannot by itself bound a tensor's backing storage. Validate byte products against machine addressability before allocation. Budget live device bytes, host mirrors and in-flight transfers separately.

First allocate in address order. Reuse the most recently freed index. A free entry carries no live value. Use safe Rust, with no pointer casts, arbitrary mutable aliasing or allocation in the successful hot path of the slab itself. One arena per worker avoids an atomic increment per value. A monotonically allocated region identity is shared only at arena creation. Each counter has a terminal state. A user must receive an explicit capacity or identity error on exhaustion. Avoid serialized handles or allocator addresses as cross-process authority.

## Erasure and sharing

1. A consuming interaction removes both prior occupants once. Return their values to the reducer so it can move owned children into the replacement and explicitly destroy the rest. An eraser consuming a scalar needs no heap action. Erasing the last owner of a tree requires work proportional to the owned structure released. Use a separately budgeted iterative worklist for deep structures.
2. A duplicator on a copyable value produces equal values at distinct endpoints. A unique capability must move exactly once. To duplicate a resource requires an explicit clone protocol or immutable sharing with a proved end of all uses. A borrowed read is valid only as long as its owner remains protected.
3. For bounded fan-out, keep immutable storage in the parent region and release it after all joins. If alias counts cannot be known statically, use checked counts on shared payloads alone. Increment before publication and handle overflow before changing the count. A decrement on the final user needs a visibility argument for data written by earlier users. The worker-local slab requires no such counts.
4. Never represent a graph edge with an owning reference-count cycle. [Rust documents that strong cycles leak](https://doc.rust-lang.org/stable/book/ch15-06-reference-cycles.html). A cyclic net can be represented with non-owning indices into its owning region. The region can destroy all resident payloads even if no eraser reaches the cycle. A disconnected live cycle still occupies space until explicitly consumed or the region ends. For long-lived servers, bound the region by request or transfer the closed surviving component into its next region. Unbounded strong cycles inside arbitrary user payloads remain outside this guarantee.

## Transaction boundaries

A valid dynamic handle matches the arena, index, live state and generation. The worker also needs an exclusive borrow of the arena for mutation. A copied handle does not grant another thread independent write permission. For two mutable references, reject equal indices and validate both keys before splitting storage into disjoint slices.

A two-input, one-output replacement needs **F + reusable(left) + reusable(right) ≥ 1** immediately before commitment. Validate distinct occupied keys, preflight this count, move out both payloads, invalidate both handles, and allocate the replacement from the updated free stack. If preflight fails, leave the slots and the stack unchanged and return the unconsumed result. No user destructor, callback or allocation may intervene between the two removals and publication. The storage theorem leaves connectivity to the graph layer. A general rewrite must reserve all affected peers and outgoing queue positions in addition to the two principal nodes. Any external boundary references must be updated under the same exclusive authority before another worker sees the result.

An owner can enqueue a pair of handles in a bounded FIFO and retain a cancellation ticket. On cancellation or dispatch, remove the ticket exactly once. A ticket surviving reuse must fail validation. Keep predecessor and successor links in the queue's own occupied slots so cancellation unlinks one item immediately. A cancellation of an interior item preserves the order of all other jobs. A full queue returns the job intact. The owner then waits, reroutes it under a new reservation, or cancels the request. On dispatch, validate the actual pair again. A valid queue ticket says nothing about whether a referenced node has since been consumed.

## Parallel and device boundaries

Give each mutable region a unique worker. Cross-worker traffic transfers owned values through a bounded channel or carries a request to the owning worker. A receiver cannot safely recycle foreign slots based on a local free list. Clearing a queue must explicitly settle reservations and drop remaining jobs. Serializing all mutation simplifies the proof. Parallel publication needs a synchronization argument for each boundary, including final joins and cancellation. Distinct principal nodes alone do not imply disjoint peer updates.

Batch device work by rule and shape. Store lanes of a common field contiguously when that improves coalescing. Reserve per-dispatch scratch and bound the number of emitted records. Delay reuse of device memory until every user and copy has completed. Queued erasure does not imply device completion. A fallback with explicit transfers is needed when host and device lack coherent shared memory. Measure transfer latency, allocation misses, device occupancy, divergence and synchronization costs separately.

## Evidence plan

Measure initialization, hot allocation and release, pair replacement, enqueue/cancel/dequeue, failure at capacity and teardown as distinct operations. Exercise both LIFO reuse and nonlocal cancellation. Compare a scalar direct plan against a dynamic schedule only for identical semantics. Compare the general allocator with a matched implementation using the same payload, ownership rules, checks and outputs. A path omitting identity checks is useful as a lower-cost reference but cannot establish equivalent safety. Include workloads where retained capacity hurts.

Before timing, verify item identities, stale-ticket rejection, destructor counts and output checksums. Repeat over independent seeds and record CPU, compiler, optimization flags, worker count, sample count, median, dispersion and memory accounting. Interleave comparative runs on the same host. Use a check against a straightforward queue and map implementation after every operation of randomized small traces. Test exhausted generations with a small injected bound and at the actual maximum. Track successful and rejected operations separately. Check the Rust implementation against the model independently of the Lean theorems. Broad claims require end-to-end measurements across the workload suite and evidence about actual compiler output.

## Evidence for bounded storage

[Region.lean](../proof/Region.lean) proves identity separation under monotone reservations, checked lookup, preservation of the free stack invariant, permanent invalidation after release and the condition for contracting two occupied slots. [Worklist.lean](../proof/Worklist.lean) proves exact capacity accounting, admission, cancellation, dispatch and the two pointer edits needed to splice the queue. These models use mathematical indices. In [the Rust implementation](../src/arena.rs) a vacancy at the maximum generation can become live once more. Removing that final live value permanently excludes its slot from the free stack. Terminal and ordinary empty slots share the same payload representation. The distinction is membership in the free stack. Only intrusive queue links use raw indices, confined to the exclusive owner.

Lean 4.36.0 checked the model with warnings treated as errors. Its audited theorems use only the standard axioms. The Rust checks cover terminal generations, exhausted identities, failed contractions, cross-arena handles, stale pending pairs, destructor counts, cycles and queue order. A randomized comparison checks the complete queue, including both links of every pending job, after 25,000 edits. This is separate evidence from the proofs. The concrete Rust state, platform allocator, atomic counter implementation, compiler and target code have no machine-checked refinement here.

### Single-worker measurements

On 18 December 2026, the Linux x86-64 run used Rust 1.100.0 (LLVM 23.1.5), one pinned logical CPU on a Xeon Platinum 8488C and a shared AWS host. Reproduce from the repository root with the following commands.

```sh
rustc --edition 2021 -Dwarnings -Funsafe-code -C opt-level=3 -C codegen-units=1 tools/measure_arena.rs -o measure_arena
taskset -c 0 ./measure_arena
```

The benchmark warms up once, takes 15 samples with varying deterministic seeds and alternates which payload representation runs first. Each steady-state sample processes 384 batches of 2,048 records. The workload inserts 32-byte payloads and removes them in a permuted order, comparing checksums against a separate computation. The two variants have identical validation and generation checks. Boxing adds an allocation and a payload indirection. The contraction path uses a two-slot region and keeps one output live between iterations. The FIFO run cancels half of each batch in permuted order, pops the rest, checks order and tests one rejected job per full queue. Each initialization and teardown sample averages 256 empty queues.

| Timed work | Median ns | Median absolute deviation ns | Range ns |
| --- | ---: | ---: | ---: |
| Inline payload, insert and remove | 13.19 | 0.03 | 12.97–13.37 |
| Boxed payload, insert and remove | 19.79 | 0.09 | 19.40–20.20 |
| Insert second node and contract pair | 14.57 | 0.02 | 14.49–14.65 |
| Enqueue pair and cancel or dispatch | 15.20 | 0.10 | 14.93–15.43 |
| Initialize empty queue of capacity 2,048 | 2,492.43 | 37.45 | 2,451.93–2,588.25 |
| Release that empty queue | 57.93 | 1.08 | 55.68–61.27 |

At capacity 2,048 the inline slab used 106,496 backing bytes. The boxed slab used 40,960 backing bytes and 65,536 payload bytes when full, plus external allocation overhead. The queue of handle pairs used 122,880 backing bytes. Inline storage traded higher reserved storage at low occupancy for a lower median cost of churn in this run. Retention under low occupancy, larger objects, remote workers, mixed program performance and device behavior remain separate questions. The recorded numbers include benchmark loop overhead and explicit optimization barriers. They measure storage operations only.

## Repeated pure reductions

The direct reducer has a distinct logical wire for every operand and consumes it with a checked move. These steps provide a reference for interaction counts and erasure. Repeating exactly the same finite plan need not allocate one physical word for every wire each time. A copy agent on immutable scalar data can route all its leaves to one word. The [linear scan allocation algorithm](https://doi.org/10.1145/330249.330250) suggests reusing storage once a value's interval ends. Here the interaction plan already lists every read. Counting the remaining reads implements that criterion even when one gate takes several copies of the same input.

For each gate, first record the physical locations of every operand in order. After each read, subtract one occurrence from the slot's remaining demand. A count reaching zero makes the slot available to a later write, including the write by this gate. Reserve one free slot for a live result or extend the frame if all current slots are occupied. Every leaf of its fan refers to that location. A discarded pure result needs no write. This rule requires speculative operands to be total and effect-free. Reusing an input slot requires reading all operands before writing the destination. There is no destructive alias between live outputs if the remaining demand through the chosen slot is zero.

The proof must relate the live logical values to physical scratch contents at every step, regardless of arbitrary prior bits in unused cells. A new invocation reloads every demanded parameter. This permits scratch reuse across invocations, including nonzero previous results. The guarantee concerns correct reads. Stale bytes remaining in scratch are not a secure erasure policy. Distinct trust domains need isolation or separately audited clearing. Expose a prepared schedule and explicit per-worker scratch. Keep the original reducer for tracing interactions and measuring the independent cost of preparing a schedule.

For repeated input batches, validate shapes and Boolean representations before dispatch. Give each worker disjoint output rows and its own scratch. Prove that splitting and concatenating rows preserves both output order and values. Charge the output buffer and aggregate scratch against a caller-supplied byte budget. Include preparation, thread creation, scheduler metadata, thread stacks and inputs separately in an end-to-end measurement. Test one and many workers, nonuniform final chunks, nullary inputs and empty batches. A parallel run can cost more than a sequential run for small batches. Measure both on the same input.

### Separating frequently modified frames

In an initial four-core run, a batch of 32,768 independent rows took 582 ns per row with four workers and 409 ns with one. Each worker wrote repeatedly to just 20 bytes of a single contiguous allocation. Four adjacent frames can touch the same cache line even under Rust's exclusive borrowing rules. The [Linux kernel guide to false sharing](https://docs.kernel.org/kernel-hacking/false-sharing.html) describes this coherence cost. An observation on one CPU is insufficient to attribute causation. Compare the same program and worker counts with and without spacing.

On CPUs where a line covers 16 aligned words of four bytes, leaving 15 unused words between frames guarantees that no accessed word in the next frame shares that line, even if the allocation starts partway through a line. A frame's last accessed word and its successor's first word are at least 16 words apart. For W words in each of N positive frames, charge **N × W + 15 × (N − 1)** words including spacing. The budget must include the output too. If the padding would exceed the budget, use contiguous disjoint frames. Coherence line sizes vary by platform. Spacing is an optional performance choice with no effect on results or safety.

### Checked properties and measurements

[Scratch.lean](../proof/Scratch.lean) relates an abstract schedule to the original interaction reducer. It requires storage reuse only after the last read and separate homes for demanded parameters. Under these conditions it proves equality for arbitrary scratch contents. It also proves that splitting ordered batches preserves all results, every accessed word fits the frame allocation, and the proposed spacing separates writes under the stated line-size assumption. These theorems do not verify the Rust schedule builder, OS scheduling or hardware behavior. The [implementation](../src/mir/net/prepared.rs) checks the remaining reads at preparation time. Its [tests](../src/mir/tests.rs) compare generated methods against direct evaluation and exercise invalid arguments, frame sizes, aliasing, uneven partitions and both memory budgets.

The following commands reproduce a timed run on Linux from the repository root. Select four logical CPUs on different physical cores. This build uses Cargo's library output and the dependency directory chosen by the installed Rust toolchain.

```sh
cargo build --release --lib --locked
dep=$(find target/release -name 'libhttparse-*.rlib' -printf '%h' -quit)
rustc --edition 2021 -Dwarnings -Funsafe-code -C opt-level=3 -C codegen-units=1 \
  --extern sator=target/release/libsator.rlib -L dependency="$dep" \
  tools/measure_scratch.rs -o target/measure_scratch
taskset -c 0-3 target/measure_scratch
```

On the same host and compiler as the slab test, [the benchmark](../tools/measure_scratch.rs) executes independent rows of two input words. Each round performs a square, addition, XOR, comparison and selection. One warm-up precedes 11 measured samples with rotating order and changing inputs. Each result is compared with a separate computation. Row times include allocating and writing the output. Batch times also include validating inputs, creating the worker frames and starting and joining any threads. Building the original net, generating inputs and comparing the finished rows fall outside the timings.

| Rounds | Rows | Direct | Worker | Batch, one | Batch, four packed | Batch, four spaced |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 262,144 | 60.02 ± 0.14 | 23.92 ± 0.13 | 22.41 ± 0.18 | 15.81 ± 0.69 | 13.21 ± 0.21 |
| 32 | 32,768 | 1,215.36 ± 4.78 | 458.73 ± 1.92 | 458.90 ± 1.42 | 774.23 ± 8.54 | 240.95 ± 1.94 |
| 32 | 64 | 1,201.81 ± 25.16 | 454.33 ± 6.64 | 455.92 ± 6.56 | 1,843.48 ± 124.42 | 1,401.52 ± 139.56 |

Entries are median nanoseconds per row ± median absolute deviation. The direct reducer allocates checked logical wires and counts interactions. The reusable worker handles one row per call and omits that bookkeeping. Preparing the immutable schedule from a compiled net took 140 ns for one round and 2,168 ns for 32 rounds in the large batches, averaged over 256 preparations per sample and then summarized by their median. Preparation therefore has a cost for infrequently used plans.

| Rounds | Logical wire bytes per direct call | Immutable schedule bytes | Scratch bytes per worker | Four packed frames | Four spaced frames |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 96 | 140 | 16 | 64 | 244 |
| 32 | 2,824 | 3,240 | 20 | 80 | 260 |

These sizes cover backing words and instructions only. The prepared schedule borrows the source function and can release the temporary compiled net. The frame allocation never holds one copy per row. The measured reduction in time from separating worker writes is consistent with less coherence traffic. No performance counters were sampled. Across other CPU placements the 32,768-row separated run reached 125 ns per row, so placement and load matter. For just 64 rows, four threads cost more than one despite the spacing. Choose a single worker for small batches unless measurement supports another choice.
