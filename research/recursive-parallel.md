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
