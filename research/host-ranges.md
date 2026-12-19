# Range checks for affine host loops

## Motivation

A native CUDA host sometimes runs a serial loop over words downloaded from the device. Every source array access performs a checked lookup. When the whole set of addresses is bounded by one expression, a test before the loop can cover repeated checks. Keep the exact body, iteration order and value dependencies. In particular, later iterations may read the results of earlier writes. A range guarantee alone does not establish that iterations can be executed concurrently.

An experiment with temporary generated hosts considered overlapping vector initialization with device work, splitting the loop into batches for vectorization and checking one conservative range. Preparing the vector early did not improve the median. It could also consume unnecessary host memory when a worker fails. The single range check showed enough benefit to investigate further. Keep status verification ahead of allocation and leave device instructions and context lifetime unchanged.

## Conditions for specialization

Use an ascending loop with initial counter zero and an unsigned upper bound that is a literal or a scalar binding. Accept indices based on the counter or an immutable loop-local word initialized to the upper bound minus the counter. Each use may multiply that base by an unsigned constant and add an unsigned displacement. The multiplication and addition are the ordinary wrapping source operations. Accept one flat U32 vector per specialized loop. Require multiple accesses in straight-line code. The body can declare scalar temporaries and write indexed words. Never accept reassignment of an outer binding or a swap. Exclude nested loops, exits, storage constructors, calls with array arguments, parallel dispatch and any other means of changing the vector or the bound. A scalar call may fail. Its position in the body stays fixed.

Use the largest observed coefficient and displacement independently. If the upper bound is n and these maxima are s and d, evaluate n × s + d in 64-bit unsigned host arithmetic. All three inputs fit U32. Even the combination of all three maximal values is below 2⁶⁴. The increasing index is strictly below n, and the decreasing value lies between one and n. Modulo reduction at each step in the source computation can only decrease the upper estimate. Thus every accessed index is at most n × s + d. A zero bound performs no accesses.

For a maximum strictly below the current vector size, the [C++ vector subscript](https://en.cppreference.com/w/cpp/container/vector/operator_at) is defined for every occurrence in this loop. Otherwise execute the ordinary code with [checked lookups](https://en.cppreference.com/w/cpp/container/vector/at). The maximum is conservative. An inconclusive guard cannot cause early failure or skip the loop. Oversized generated output also falls back to ordinary checks. The original code size limit remains in force.

## Validation boundary

[HostRanges.lean](../proof/HostRanges.lean) proves the integer inequalities, guard computation and equality of checked and guarded operations on traces with fixed storage. It covers reads following writes, unrelated failures and the ordinary fallback for an out-of-range estimate. The matcher must enforce the syntactic restrictions and the host ABI must provide 32-bit words and a 64-bit size type. Test unsupported bodies, inconsistent indices and both paths. Verify the exact device image separately.
