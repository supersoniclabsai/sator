# Scheduling checked updates across rows

## Which updates commute

A `checked def` can change a field at a named position or visit every row in a loop. The [type checker](../src/tenet/indexed/parse.rs) requires each loop to visit the full interval from zero to the declared count. Inside that loop it allows access only to the current row. The rectangular layout puts every field of every vector at that position into one row. The loop can also read scalar parameters. It has no I/O, allocation, nested calls or partial arithmetic. Locals end with the loop body.

This restriction gives a simple test for legal fusion. Given two consecutive loops with row transformations `f` and `g`, a visit to row `i` computes `g(i, f(i, row))`. Values inside the row may depend on earlier stores. Do not reorder expressions or evaluate all right sides against the original row. Each body gets its own local scope. A read or write at a named pointer outside a loop can see another row. It ends a group even when the next loop writes another field. Finish every worker before evaluating such a command. Two indices into the same region can coincide.

The [LLVM loop fusion analysis](https://llvm.org/docs/LoopFusion.html) describes the general dependence and control flow constraints on moving iterations. The indexed subset rules out varying trip counts and cross-iteration dependencies by construction. A sequence of `s` adjacent sweeps over `n` rows therefore needs one traversal of `n` rows instead of `s * n`. It still performs the operations specified by each body. The amount of memory traffic saved depends on the layout, cache and optimizer.

## Proof obligations

1. Represent a scheduled group by a nonempty list of row functions. Expand the entire plan back to primitive point stores and sweeps. Check that expansion is definitionally equal to the original command list, including every point and its position.
2. Model the completion order of each group by an arbitrary permutation of all bounded row indices. Prove each row is written exactly once in the traversal, including zero visits for an empty input. Distinct rows have disjoint flat addresses by [address injectivity](../proof/IndexedMemory.lean).
3. Prove by induction over the functions that the final value in each row equals the value from the series of whole-store sweeps. Prove by induction over the plan that all observed cells agree with the original program after any legal completion order. Transfer the write frame and every postcondition from the original proof.
4. Check the [chunk partition](indexed-dispatch.md) and the [packed format](indexed-bytes.md) separately. The expected observable is the byte stream of all mutable regions in argument order. A partial result has no successful observation.

## Implementation and tests

Give each worker an exclusive [mutable slice](https://doc.rust-lang.org/std/primitive.slice.html#method.chunks_mut) of complete rows. The calling thread keeps one slice. [Scoped threads](https://doc.rust-lang.org/std/thread/fn.scope.html) borrow the rest only until they finish. A failure to start or join a worker invalidates the operation. Repeating the whole sweep after a partial failure could apply some updates twice. Keep the store private until all groups, point commands and runtime checks succeed.

Compare the original and fused schedules on identical inputs with one and several workers. Cover empty vectors, incomplete final chunks, fields of different widths, repeated bindings and writes, and a point store that reads a distant row between sweeps. Reject missed or duplicated commands, swapped order, out-of-bounds indices, invalid preconditions and malformed frames. Inspect the number of active workers as well as the output. Compare complete processes and isolated updates separately before attributing performance to scheduling.

The formal model starts with the typed commands and the generated schedule. The parser, conversion to logical terms, Rust emitter, Rust compiler, host scheduler and physical machine remain trusted. The permutation argument applies to successful traversals of complete rows. It makes no guarantee about elapsed time or available resources.
