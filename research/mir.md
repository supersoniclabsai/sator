# Scheduling scalar interactions in MIR

## Scope and evidence

The scalar path handles finite, pure, first-order graphs. Every input is a copyable 32-bit word or a Boolean encoded as zero or one. A closed invocation supplies every parameter. The scheduler relies on a topological numbering, total arithmetic and the absence of effects. Partial functions, resources with observable destruction and floating-point reassociation need separate rules.

[Hassan, Mackie and Sato, sections 4 and 5](https://arxiv.org/abs/1505.07164) separate the interface, active equations and agents. Their low-level representation allows a general stack of equations and discusses reusing the two agents of a redex. This raises two decisions for the scalar fragment.

* A general active stack can discover dynamic pairs but also needs indirections and allocation. For a finite graph the schedule of strict interactions is known after linking. Store one ordered plan and compute the size of its port arena before execution. The runtime still performs the pair interactions. No dynamic agent address has to survive a release.
* Allocating every agent at the largest arity avoids fragmentation but wastes space for values. Store a value as a word on an occupied wire. Represent the fan of a producer by an interval of distinct leaf ports. A copy splits off the first port and leaves another value facing the remaining fan. A right-operand continuation lasts for one step, so it can live in a local variable.

## From links to a plan

Inlining binds local argument indices to caller value ids. Multiple formals may refer to the same immutable argument. Each new local definition gets a fresh id, and only the caller's mapping for the result is extended. A call with the same method id and the exact same ordered actual ids may reuse its previous output. Hashes accelerate this lookup. A hit requires equality of the complete key. Use an explicit stack so a long call chain cannot overflow the process stack. Reject cycles, validate the graph and count expansion work including actual arguments. A repeated call with distinct actuals can require exponentially many distinct instructions. Stop with a resource diagnostic before exceeding the budget.

Compute the demand sequence of a return from its result port. For a binding, demand its operands in principal and auxiliary order, followed by the continuation's demands with its result id removed. A producer receives exactly the demands for its output. Earlier ids cannot refer to a future output. This permits two linear passes over a topological array. Count all uses including return, prefix-sum the counts, then assign the next free leaf in the producer's interval to each use. Repeated operands have distinct leaves. Check interval exhaustion, consumption and final output. Space is linear in producers plus operand occurrences. No intermediate expression tree is expanded.

## Active pairs

| Principal pair | Rewrite |
| --- | --- |
| Word and eraser | Consume the word |
| Word and copy | Emit equal words on disjoint outgoing wires |
| Word and binary agent | Capture the left value, expose a continuation on the right wire |
| Word and continuation | Consume the right value and route the ordered operation result |
| Guard and switch | Connect the chosen arm to the output and attach an eraser to the other arm |

An interval of one leaf is a wire and takes no copy interaction. The return is an interface port. Each nonempty fan with n leaves requires n − 1 copies. An empty fan requires one eraser. Each binary agent contributes two interactions. A switch contributes a guard interaction and one erasure. This yields an exact work count for scalar reduction. A checked read takes ownership of the occupied slot and empties it. A checked write requires an empty slot. After return the live count must be zero. There is no need for generation tags in a single invocation with no slot recycling or escaping handles.

## From a plan to scheduled code

Schedule the same gates on symbolic value ids. Binary agent and continuation become one instruction, a copy becomes a shared immutable value id with separate uses, and an eraser creates no machine instruction. The reference path retains the individual interactions and their counts. A final backward reachability pass may remove producers outside the result's demand cone. This is valid only for total, pure computations.

The [LLVM global value numbering implementation](https://github.com/llvm/llvm-project/blob/main/llvm/lib/Transforms/Scalar/GVN.cpp) includes type, opcode and operand numbers in expression identity. Its commutative cases canonicalize the two operands. In a straight-line graph every earlier definition dominates subsequent uses. Retain the first identical typed definition, preserve operand order for comparisons and subtraction, and distinguish a Boolean literal from the word with the same bits. Canonicalize commutative operations so literals are on the right. Fold fully known operands by the same word operation as the numeric reducer. Use identities, repeated operands, constant guards and equal arms only when the value is preserved for all inputs.

Fuse consecutive additions, low-word multiplications and bitwise operations with a known right operand by combining the two literals. The modulo-2³² operations admit reassociation using the [Lean bit-vector lemmas](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/BitVec/Lemmas.lean). Other uses of the intermediate keep their original definition. Remove the producer only if it becomes unreachable. Boolean and word results retain their types. No rewrite is licensed merely by the size of the reduction.

## Verification boundary

The Lean model must show that supplying the demanded wires yields the same word as straight-line evaluation and consumes all leaf ports. Quantify over an arbitrary suffix of demands to cover aliases and repeated operands. Prove preservation of older caller values and substitution of the callee's parameters under fresh renaming. Prove the algebraic identities and replacement under a continuation, including erasure outside the demand cone. Use a separate negative test for each validation failure and compare unoptimized and optimized execution on the same inputs. A proof of the functional model leaves the mutable arena, parser, ABI and final instruction encoding as separate verification obligations.
