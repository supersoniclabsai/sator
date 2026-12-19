# Interaction nets, memory and scheduling

## Reduction semantics

[Hassan, Mackie and Sato](https://arxiv.org/abs/1505.07164) describe a calculus, a concrete representation and compilation of interaction rules. An agent has one principal port and a fixed number of ordered auxiliary ports. A wire uses a port once. The open ports form the interface. A principal-to-principal connection is an active pair. At most one rule may apply to a pair of symbols. Replacement preserves the ordered boundary and creates fresh internal wires. A collection of data dependencies alone does not supply those laws.

Represent an interface by typed endpoints with opposite polarities. Attaching two outputs, connecting an endpoint twice or forgetting to account for an input is an error. An explicit eraser consumes an unused value. A duplicator has two distinct outputs and can meet a copyable value. In a finite scalar net use the following interactions.

| Pair | Boundary after interaction |
| --- | --- |
| Value and discard | Empty |
| Value and copy | Two values on distinct outgoing wires |
| Left operand and binary operator | A continuation carrying that operand faces the right input |
| Right operand and continuation | The word result faces the output |
| Boolean and switch | Route the selected result and dispose of the other pure branch |
| Constructor and matching destructor | Connect the corresponding fields with their continuations |

A stack of pending interactions is sufficient for a sequential evaluator. A word can be stored in an immediate field. A waiting operand must be stored or scheduled, never read as an initialized result. Lower multiple uses into a tree of copies. Avoid materializing the tree for unboxed immutable words when the register allocator can satisfy the same reads. A well-typed, closed, finite arithmetic net should reduce to one output. Prove this by a structural evaluation simulation. General recursion does not inherit termination.

## Ownership at the boundary

[RustBelt](https://plv.mpi-sws.org/rustbelt/popl18/paper.pdf) justifies unsafe abstractions with semantic obligations. [Oxide](https://arxiv.org/abs/1903.00982) models loans explicitly. For nets the critical object is the right to mutate an endpoint and its peer. A handle that locates a slot does not grant this right.

| Resource | Permitted sharing | Required proof |
| --- | --- | --- |
| Unboxed number | Copy | Copies have equal bits and distinct outgoing endpoints |
| Owned node | Move exactly once or erase through its destructor | No second consumer or double release |
| Shared view | Read until the last loan ends | No concurrent mutation, destruction or reuse |
| Exclusive view | One live writer | Other readers and writers excluded |
| External buffer | As specified by its device and allocator | Owner stays live through completion and releases exactly once |

Use safe Rust, private arena indices and generation tags. An access checks the arena, bounds, generation, occupancy, port number and authority. On release increment the generation. At the last representable generation retire the slot permanently. A stale handle must never revive through wraparound. An arena ID must have its own lifetime or non-repetition argument. A node referenced by a queued interaction remains pinned or is revalidated before use. Prohibit raw pointers in safe source and validate sizes before conversion to machine indices. Allocation failure must leave the old net intact. Reuse requires proving exclusivity and that every old peer has been detached. Include cancellation and destructor paths.

A rewrite reserves the two principals, any peer endpoints it will update and capacity for its result. Validate all preconditions before publishing. On failure release the reservation without changing the net. Under exclusive access rewire the boundary, invalidate consumed capabilities, then publish new pairs. For a partitioned runtime give a worker exclusive ownership of a region. Cross-region messages transfer ownership or immutable data. Do not infer safety of parallel writes merely from distinct principals. Two disjoint pairs can still share a boundary wire.

## Scheduling and optimization

Prove commutation for disjoint read and write sets. For shared endpoints give each operation a linearization point or serialize it. Prove that each accepted schedule preserves the interface, cannot race and cannot create two live owners. Prove eventual delivery under a stated fairness assumption. Validate implementation-specific synchronization against a weak memory model before enabling lock-free reclamation. A sequential proof does not justify relaxed atomics.

Use specialized fast paths for statically known active pairs. Keep a reference reducer and compare its entire output with specialized execution. A pure producer and its unique consumer can become one machine-code region when the intermediate is private. Require a proof that no other interaction observes the removed step, no externally visible effect disappears and allocation behavior meets its contract. Sharing a result through an explicit copy may prevent contraction. Preserve the value at every use when optimizing it.

A finite trace experiment used a reader interleaved with two writes. Starting at 3, increment then double. Publishing both writes allowed reads of 3, 4 and 8. Publishing a single fused update allowed only 3 and 8. Keeping the intermediate private also allowed only 3 and 8. This excludes unrestricted trace equality under fusion. It leaves open a refinement under a less discriminating observation model. The same concern applies to profiling counters, asynchronous cancellation, memory failures and I/O.

## Runtime measurements

Record logical interactions separately from dispatches, allocations, bytes copied, queue operations and peak live slots. Check whether batching amortizes scheduling cost. Compare sequential, parallel and fused runs with the same inputs and failure policy. A win on an arithmetic kernel cannot justify a claim about graph allocation or parallel throughput. Measure sustained mixed workloads and determinism over multiple independent nets, including reused slots and cancellation. Record failures and timeouts alongside successful runs.
