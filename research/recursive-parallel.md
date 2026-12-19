# Running independent recursive calls on the CPU

## Scope and semantics

The [interaction machine](dynamic.md) installs a checked definition and dispatches active pairs from an ordered queue. A definition may call itself through a lifted branch. Two unconditional calls are both strict even if a later selection erases one answer. A lifted conditional installs only its chosen arm. In a scalar definition all input wires have known values, every action reads earlier wires and every action owns fresh output wires. This allows a finite classification within a template, even when the call graph contains cycles.

The [Cilk work and span analysis](https://doi.org/10.1145/324133.324234) motivates extracting independent recursive subcomputations. [Rust scoped threads](https://doc.rust-lang.org/std/thread/fn.scope.html) permit those computations to borrow a checked program and return results before the caller proceeds. Independent subtrees in one request are the unit of parallelism. A single loop over unrelated inputs would measure a different property.

### Shared recognition

Begin with the selected entry. Number reachable definitions in discovery order, following both targets of a lifted branch. Ignore unreachable definitions when deciding eligibility. Accept scalar U32 and Bool parameters, intermediate wires and results. Reject closure construction and application. Preserve the original wire indices, including both outputs of a copy. Limit the plan to 64 reachable definitions, 4,096 actions in total, 1,024 wires and 16 child calls per definition. The existing signature checker also caps parameters at 16.

For each checked template mark the parameters independent. Visit the actions in order. A literal, binary operation, copy, eraser or strict selection belongs to the initial phase if every input is independent. Otherwise it belongs to the join. Propagate that classification to every output. For each direct call or lifted branch, require that **all** inputs, including the guard, are independent. Collect the target, optional guard and second target, arguments and unique result wire. Mark this wire dependent. Reject any template that uses a dependent value in another call. The join obtains results by wire, preserving subtraction order and any later uses independently of completion order.

All initial operations are total on checked arguments. Operations moved ahead of a call or a join do not read any result of the operation they pass. The earlier operation cannot read an output defined later in source order. Fresh outputs are disjoint. Consequently a swap leaves every wire unchanged. This applies to swapping a strict call with an earlier join operation too. Repeated legal swaps yield the three phases on any completed call tree. Branch selection is local to a call and precedes the installation of the target. Discarded strict results must still finish. There is no assumption that a recursive program terminates.

### Accounting

Charge the external output once, including one interaction and one node. A frame reserves the definition's original installation size, including parameter values and nullary ticks. A checked frame uses at most twice that many scalar wire slots. Its interaction cost is determined before activation.

| Rule | Interactions |
| --- | ---: |
| Literal | 0 |
| Copy or erase | 1 |
| Binary operation | 2 |
| Strict select | 2 for the guard and the discarded producer's eraser |
| Direct call | Argument count, or 1 for a nullary tick |
| Lifted branch | 1 for its guard plus the argument count |

A selected child pays for its own activation. Reserving a parent's entire local work in advance includes its join. This permits a failure to stop without publishing a partial answer. Completed trees pay the same interaction count as the graph. A frame reservation is held until join and then released. Peak live slots depend on scheduling. Exact queue behavior, statistics and explicit graph budgets continue to use the FIFO driver. Ineligible CPU programs enter that driver before any speculative execution.

## Validation plan

Prove legality of independent reorderings, ordered joins, guard choice, action costs, reservation and bounded evaluation before using the corresponding transformations. Test a single-entry two-child recurrence, an order-sensitive tree carrying a second parameter, a Boolean return, nullary and selected targets, strict selection, erasure and nontermination. Reject calls that consume another call's answer. Compare checked values and exact interaction counts with graph reduction on small instances. For larger cases use a separate scalar calculation. Test node and interaction exhaustion individually, including off-by-one limits. Never retry a failed activation under a fresh budget.

Compare one and four workers on the same pinned host, with identical inputs and caller participation. Require direct evidence of at least two worker threads doing recursive work, as well as agreement of standalone executables and the interpreter. Measure both small calls and larger regular and irregular trees. Record any scheduling overhead on short inputs. The proof obligations concern the scheduling model and separation of computed values. Verification of the Rust compiler, OS scheduler and hardware remains outside the model.

## CPU execution

Use the same finite-tree semantics as the [GPU recursion model](../proof/RecursiveGpu.lean). Expand complete layers up to a fixed cut. Retain the initialized parent wires and the call sites in source order. Stop before opening more than 24 layers or forming a frontier wider than 16. Opening is optional and must leave room for a private stack for each root of the next layer. Reserve at least 16 times the largest frame per root before widening. The cut is independent of the configured worker count. Split the remaining node credits equally among frontier roots. A lane owns a depth-first stack of indices and words. It advances a child counter only when a child has been admitted, then stores the returned value in the corresponding parent wire. The stack unwinds iteratively. Join layers in reverse order, consuming frontier answers in child order. Retained prefixes are never repeated.

Treat the step limit as one shared account. Give each unfinished subtree an equal allowance for the current pass and recover its unspent allowance at the barrier. A lane can stop just before a debit without losing the continuation. The initial short pass stays on the caller to finish small inputs locally. A subsequent team takes exclusive ownership of remaining stacks and runs subtrees independently. The caller participates. To prevent a large indivisible charge from blocking progress, complete outstanding stacks serially after the parallel phase with all remaining credit. Never charge an already initialized parent twice. Failure to reserve nodes or obtain the full charge aborts the request. Drop all private storage after a failed request. No answer becomes visible unless all children and joins have succeeded.

The one-worker path uses the same cut, reservations and mathematical result. Each traversal requires at most twice its node allowance in scalar slots and at most one continuation record per node. An extra query holds up to 16 scalar arguments. Use bounded host loops even for an unbounded recursive definition. The [scoped thread builder](https://doc.rust-lang.org/std/thread/struct.Builder.html#method.spawn_scoped) lets thread creation fail explicitly. Avoid a host call stack per guest call, raw pointers and a tracing collector.

### Tail positions below the cut

The presence of a fork somewhere in the reachable call graph does not imply that every invocation takes it. A guard can choose a long chain of single-child calls. Keeping a full continuation for each such call can exhaust a lane even though none of those parents will use its local state again. [Clinger's analysis of proper tail recursion](https://doi.org/10.1145/277650.277719) describes why space behavior matters independently of the final value.

Use a conservative test on the checked plan. A frame must have exactly one call, no actions in the join, and its result must be the output wire of that call. A lifted branch counts as one call because its guard chooses one child. A strict selector, an erased result or a post-call operation disqualifies the frame. Debit the complete activation before running its initializer. Check the node reservation even for an activation that will immediately release it. Copy the selected child's arguments into the lane's pending query, pass it the original caller's destination, then release the parent words and node reservation. The child must pay its own charge on admission.

Each lane owns one pending query. A suspended sibling counter already points past that query. Replacing a pending query by a tail call never increments a sibling counter. Pausing before its charge preserves the target, arguments and destination. Thus even a sequence of yields in a long chain cannot repeat an initialization or skip a sibling. Every forward step has a positive interaction charge, including nullary calls. Cyclic tails therefore terminate with an interaction error once credit runs out.

The proof in [ForkExecution](../proof/ForkExecution.lean) treats forwarding as a finite chain. Removing these continuations preserves the delivered word, all charges and the absence of an answer on failure. The transient node requirement of two successive frames is the larger reservation above the retained prefix. The prefix itself is kept through the join. A non-tail path still consumes one continuation for each live ancestor. Test both selected arms, deeply nested tails inside a subtraction, exact-credit and short-credit runs, and an infinite single-child cycle with a finite budget.

### Selecting the CPU path

Automatic CPU execution requires an eligible plan with at least one reachable frame containing multiple independent calls. A dependency through an operation, a copied result or a guard excludes that plan. The interpreter and standalone emitter then both use the FIFO machine. Explicit graph requests via `reduce`, `--stats`, `--no-opt`, `--nodes` or `--steps` also keep graph execution. The automatic library entry points accept their own limits and enforce them on the selected schedule.

`ROTAS_THREADS` accepts 1 through 256. The automatic default uses the host's available parallelism up to that limit. Each request uses at most 16 workers including its caller. WebAssembly uses a single worker. A probe of up to 384 interactions per lane lets the caller finish small inputs before starting any workers. Setting `ROTAS_NET_CPU_STATS=1` prints the actual team size, frontier width and interaction count of a successful automatic fork on standard error. The ordered graph path ignores these controls.

### Layout and lane assignment

Exclusive Rust borrows prevent races. Hardware cache coherence still operates on a block of bytes. Neighbors in an array of lane records repeatedly change counters, vector lengths and pending arguments during traversal. A shared cache line can make two cores exchange ownership even when they never access the same byte. The [Linux discussion of false sharing](https://www.kernel.org/doc/html/latest/kernel-hacking/false-sharing.html) describes this pattern. We can isolate the records while retaining ordinary `Vec` allocation. Rust's [type layout rules](https://doc.rust-lang.org/reference/type-layout.html) allow an increased alignment on the lane record and guarantee that its stride is a multiple of its alignment. Choose 128 bytes, which covers 64-byte and 128-byte cache lines. Rounding an existing record size to this alignment adds at most 127 bytes per record, or 2,032 bytes for 16 records. The stack allocations keep their existing sizes. Layout can vary across Rust targets. The separation argument applies when the actual line size divides the alignment. It says nothing about speculation or unrelated allocations.

Label the unfinished jobs in frontier order. Consecutive rows have one column per worker, with a possibly short final row. On even rows use the column as the worker index. On odd rows use the last column minus the column. This spreads early and late siblings across workers when subtree costs change with the branch. The pattern cannot guarantee equal time on arbitrary data. It is a permutation of each full row and a one-to-one map on a partial row. It requires no mutable queue, new calls or changes to the fuel allocation. A lane carries its own private continuation and writes its answer to its original slot. The join walks those slots in source order.

Prove the row permutation, the inverse mapping back to a job index, the disjoint cache line ranges for aligned records and the padding bound before using either change. Test every team width and partial row allowed by the frontier limit. Compare aligned and unaligned runs on identical processors, with the assignment policy varied separately. Check values, interaction charges and worker counts before timing. Use full-process and repeated invocation timings separately so startup is visible.

## Reproducing the CPU measurements

Build the compiler and choose four available Linux logical CPUs on distinct cores. The run below used 24 through 27.

```sh
cargo build --locked --bin sator
python3 tools/measure_recursive_cpu.py target/debug/sator --cpus 24,25,26,27 --out target/recursive.json
```

The [runner](../tools/measure_recursive_cpu.py) reuses five inputs and their Python oracles from the recursive device tests. It requires only Python and the native toolchain. A fixed four-CPU affinity applies to both thread counts. Both modes make two untimed warmup pairs, then take 24 measured pairs, alternating the order of the thread counts. The mixed binary and ternary trees cycle seeds 7, 123456789 and 4294967295. Every invocation is checked against the mathematical result. A separate diagnostic run checks the worker count and equal interaction charges. The JSON report records program, source and tool digests, arguments, answers, raw nanoseconds and medians.

Process time measures one complete native program with standard output and error captured. The internal measurement replaces only the generated Rust `main` with a loop. After one checked evaluation per process it times 12 successive calls to the same generated `evaluate` with a result check on each call. The small control uses 128 calls. Argument decoding, credit allocation, thread creation, joins and teardown are included in every call. Loading the program and writing the final result are outside the internal timer. Both modes compile outside the timer with Rust 2021, `-O -Ccodegen-units=1 -Cstrip=symbols -Dwarnings`. The compiler itself is a debug build. Reported values are median milliseconds per call. The ratio divides the one-worker median by the four-worker median.

### Observations on a shared Xeon Platinum 8488C

The host ran Linux and Rust 1.100.0. The benchmark process had niceness 5. A diagnostic run with the first seed found 16 frontier lanes in each large binary tree and 9 in the ternary tree. All four large cases used four workers when requested. The control finished in the probe on one worker for both configurations. It had the same interaction tally in each run.

| Case | Interactions | Process 1T | Process 4T | Ratio | Internal 1T | Internal 4T | Ratio |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Fibonacci 23 | 880,979 | 3.9716 | 2.2335 | 1.778 | 3.2752 | 1.3182 | 2.485 |
| Mixed binary tree 14 | 770,016 | 1.9384 | 1.2725 | 1.523 | 1.2586 | 0.4374 | 2.878 |
| Boolean parity 22 | 601,784 | 2.7477 | 1.5488 | 1.774 | 2.0609 | 0.7290 | 2.827 |
| Ternary tree 9 | 531,422 | 1.8196 | 1.2298 | 1.480 | 1.0781 | 0.4005 | 2.692 |
| Fibonacci 9 | 1,032 | 0.7274 | 0.7102 | 1.024 | 0.0371 | 0.0371 | 0.999 |

Running the same tool with the earlier scheduler from revision `77c0d50` gave four-worker internal medians of 3.6935, 1.3074, 2.5995 and 1.4387 ms for the four large cases in table order. One-worker internal medians were 3.0979, 1.2583, 1.9831 and 1.0517 ms. Single-worker evaluations took up to 5.7% longer after the change. The builds ran sequentially and all 480 measured outputs per build agreed.

A separate diagnostic isolated the layout and routing effects in the generated scheduler. It rotated four combinations in one binary, timing eight direct calls to `parallel::run` per sample over 12 measured rounds after two warmups. On the mixed tree, alignment alone reduced the four-worker median from 1.31 to 0.45 ms. Reversing alternate rows alone yielded 1.29 ms. On the irregular Fibonacci tree, reversing the rows reduced the aligned median from 1.71 to 1.33 ms. These observations are consistent with cache line contention and load imbalance. The experiment did not sample hardware coherence counters.

Worker availability matters. A separate run with a busy sibling hardware thread at the start measured internal ratios from 1.68 to 2.67 on the same four large inputs. Neither run predicts a universal speedup. Launch costs, branch distribution and other CPU activity can change the outcome.
