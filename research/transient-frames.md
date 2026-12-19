# Temporary wire storage for short CPU activations

## Scope

The automatic CPU fork scheduler uses indexed continuations beneath a bounded frontier. The interpreter and emitted Rust share the scheduler in `src/dynamic/parallel.rs`. The existing [parallel execution model](recursive-parallel.md) charges a frame before initialization, retains a parent until its ordered join and releases a forwarded frame before admitting its child. Those decisions constrain storage lifetime.

A frame with no child finishes immediately. A recognized tail frame has one call, an empty join and the returned wire of that call as its own result. It constructs one owned query, overwrites the destination with the incoming destination and releases its wires. Neither case can suspend with the new wire slice alive. Frames with a nonempty join can stay on the stack even if they have only one child. Erased strict calls and conditional branches still follow the checked plan. Frontier expansion and all retained frames keep the existing layout.

## Candidate and alternatives

The current [Vec::resize](https://doc.rust-lang.org/std/vec/struct.Vec.html#method.resize) appends zero words to an already reserved lane buffer. The frame copies its parameters into that prefix, runs its initializer and uses the suffix until a later [truncate](https://doc.rust-lang.org/std/vec/struct.Vec.html#method.truncate). A short-lived frame performs the size updates even if the vector never needs to grow. This motivates removing the temporary append and truncate in exactly the two cases above.

Use at most 32 local U32 words, 128 bytes, for one active short frame. The fixed limit bounds temporary storage per worker independently of guest depth. Expose exactly the declared wire count to the existing operations. Zero the entire visible local frame before copying the argument prefix. All remaining storage belongs to the continuation vector. Large leaf or tail frames use the original vector path, as do every retained parent and every frame opened above the cut. An iterative worker can have only one such temporary live at once. A team of at most 16 workers needs at most 2,048 bytes of local word payload across active workers. This counts array elements only. Compilers can optimize away or add stack objects and padding.

The [array expression](https://doc.rust-lang.org/reference/expressions/array-expr.html) `[0u32; 32]` is a bounded local value with a known element count. A mutable slice lends its active prefix to the existing checked initializer. The query contains a scalar target, a scalar destination and copied scalar arguments. The other return is a single word. Rust's safe types keep a borrow of the local slice out of the returned objects. No heap allocation, raw pointer, recursive host call or global scratch area is needed for this storage. Larger arrays would consume more local space and initialization work. Narrowing query arguments is a separate change to the interface and does not follow from these lifetimes.

## Invariants to prove first

- For any arguments that fit the frame, the active prefix of the local buffer has the same length and initialized words as the appended slice. The old retained prefix is recovered unchanged on return. A leaf may write only its designated parent slot or publish the root answer.
- The yield test precedes node admission, even if both limits are too small. A yield preserves the pending child and sibling counters. Successful admission deducts the charge once and reserves all logical nodes. A returning frame releases exactly that reservation, regardless of its physical storage.
- Forwarding preserves the target and argument values and transfers the original destination. It never advances a sibling counter twice. A retained frame never enters the temporary path. Words for future child results therefore survive until the matching join.
- Prove equality of the observable step including credit, node usage, sibling position, pending query, words and answer. Lift it to every finite sequence of steps and arbitrary intervening scheduler actions including refills and joins. This covers deep and nonterminating guest programs at every finite budget. The theorem need not assume termination.
- Reuse [ForkExecution](../proof/ForkExecution.lean) for the stack bound and reclamation of appended words. Model initialization, child selection and finishing as deterministic functions of the exact local slice. Rust slice bounds, code generation, machine behavior and performance remain separate test obligations.

## Selecting the implementation

The ahead-of-time emitter specializes initialization and completion for each checked template. Its wire operations index fixed slots. The dynamic interpreter instead executes a sequence of instructions with runtime indexes. It may pay for extra branches and slice selection without the same opportunity for specialization. Compare the two paths separately. Keep the optimization behind a compile-time property of the code implementation, with the ordinary lane storage as the default. Generated code can opt in without changing input-dependent scheduling, configuration or the public command line. Prove that either choice has the same observable step, independently of the size bound.

## Validation

Check widths at the threshold and on either side. Exercise empty and full argument prefixes, nonzero continuation prefixes, joins, both conditional arms, long tails, insufficient fuel, simultaneous exhaustion, insufficient node capacity and exact limits. Compare the graph and automatic schedule on finite examples and verify standalone executables with warnings and overflow checking enabled.

For performance, compare the unchanged and modified scheduler from identical sources and compiler flags on a fixed CPU set. Rotate execution order, verify answers and interaction counts, warm up and retain raw per-result timing samples. Include short and long workloads, leaf-heavy and branching trees, asymmetric ordered joins, chains beneath a fork and wide fallback frames. Keep interpreter, native process and repeated native invocation costs distinct. Microbenchmarks of one frame shape cannot justify a claim across all programs.
