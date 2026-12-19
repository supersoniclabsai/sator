# Checked native loops and buffers

A scalar rewrite is a poor representation of every element of a long recurrence. A dense kernel can instead consume an exclusive buffer, apply a sequence of value or storage transitions and return an owned result. A read-only slice can be shared across independent activations. A mutable slice has one caller at a time. The initial native backend treats a kernel as a separate method family with one owner per buffer. It does not yet lower arbitrary interactions to loops.

## Boundaries

* `U32` arithmetic is modulo 2³². Mask shift counts to five bits. Unsigned quotient and remainder require a nonzero divisor. Bounds violations and zero divisors end the computation with an error. They never give a value that could be certified.
* Binary32 operations round at each ordinary arithmetic operation. Preserve source expression order across assignments. Explicit numeric casts saturate float-to-word conversions as in the [Rust cast specification](https://doc.rust-lang.org/reference/expressions/operator-expr.html#numeric-cast). Reinterpretation uses IEEE bits. Hardware differences in NaN payloads need a separate policy. Never introduce reassociation when splitting up work.
* A tuple holds values. An array is moved when returned from a function. A shared argument borrows its storage for the call. A mutable argument requires an exclusive reborrow. The native backend must preserve the [rules for references](https://doc.rust-lang.org/reference/types/pointer.html) and retain indexing checks. Code outside the language cannot be interpolated into generated functions.
* A counted loop visits all indices in a half-open interval in order. A conditional chooses only one successor. An invariant is preserved by any finite sequence of successful steps preserving it. Recursion and condition-controlled loops need a termination argument to establish totality. Native programs have finite stack, allocator, CPU and thread budgets. Memory safety alone supplies no service-level availability guarantee.

## Partitioning

Use contiguous chunks on CPU. Assign each index exactly once. Each task reads immutable input and owns its portion of the output. [Scoped threads](https://doc.rust-lang.org/std/thread/fn.scope.html) join before those borrows expire. Compare a partitioned map to a sequential one by induction on the list of chunks. For an unsigned sum, associativity of modular addition justifies local accumulators and a final reduction. Empty work produces the identity. Limit nested scheduling so small inner loops can remain local. Try more chunks than workers if stragglers dominate. Account separately for allocation, work and synchronization in any comparison.

At a device boundary, a worker's local state must fit the target, with explicit dispatch limits, transfer lifetimes and shared input layout. A CPU borrow proof cannot justify a raw device pointer. Do not label host parallelism as GPU execution. See [compute](compute.md) for device assumptions.

## Verification

`Kernel.lean` models bounds-checked functional updates, commutation of independent writes, trace invariants, ordered map over arbitrary partitions and deterministic word reduction. The model is parametric over element computations. Its conclusion assumes the same successful computation in each lane. Rust's type and borrow checker, its standard library, code generation and the target ABI remain trusted. The proof does not certify generated machine code, roundoff, termination, a particular workload or process isolation. Native tests must check each answer at full size, include edge cases for types and bounds, and run with several scheduling plans.
