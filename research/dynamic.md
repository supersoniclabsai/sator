# Dynamic nets and first-class functions

## Choice of representation

The acyclic backends can assign a leaf to every future use before a method starts. A recursive call can create an unbounded number of new uses over time. Keep that case in an explicit graph. [Hassan, Mackie and Sato](https://arxiv.org/abs/1505.07164) model equations between agents and a free interface. The dynamic representation stores both directions of every wire. This costs an additional endpoint reference but permits constant-time cuts, reciprocal-link checks and replacement of just the active pair. An ordered queue of active equations yields a deterministic execution order without searching for a ready rule.

The [EPFL notes on closure conversion](https://cs420.epfl.ch/archive/20/c/05_cc.html) and [Cornell notes on first-class functions](https://www.cs.cornell.edu/courses/cs4120/2023sp/notes/functional/) describe a closure as code paired with an environment. Use a checked definition index and an inline sequence of captured scalar words. An applied function is resolved from its value at run time. Its arguments consist of the stored prefix in declaration order and one new word. The prefix contains neither pointers nor function values. Copying a closure has a fixed bound and dropping one never traverses an environment graph. This choice supports functions as arguments and results, partial application, computed choice and recursive calls. More general nested environments require their own ownership and space arguments.

## Explicit assembly

A dynamic `.sasm` file begins with `sator net 1`. The module contains named `net` declarations. Every declaration in the supplied group is visible by name. Collect the signatures before checking any body to allow mutually recursive references. Reject duplicates and any undeclared target. The `sator 1` relocatable scalar dialect remains independently typed and acyclic.

```ebnf
unit         = "sator" "net" "1" line { definition }
definition   = "net" name "(" [ parameters ] ")" "->" type line
               { action line } "return" wire line "end" line
parameters   = name ":" type { "," name ":" type }
type         = "U32" | "Bool" | "Fn"
action       = wire "=" producer
             | wire "," wire "=" "copy" wire
             | "erase" wire
producer     = "word" decimal | "bit" ("true" | "false")
             | binary wire wire | "select" wire wire wire
             | "call" name "(" [ wires ] ")"
             | "branch" wire name name "(" [ wires ] ")"
             | "bind" name "(" [ wires ] ")"
             | "apply" wire wire
wires        = wire { "," wire }
wire         = "%" decimal
```

The scalar operations and decimal syntax are those of the [scalar assembly](link.md). The first input is the principal port, later inputs and all outputs are auxiliary ports. A literal is a nullary value agent with a positive principal port. A call with no parameters is triggered by an internal unit value. Zero-capture bind creates a closed function value. Parameters supply the initial producer wires starting at zero. Every action allocates consecutive new output ids. Each wire must be consumed exactly once, including return. Explicit copying and erasure make this local check sufficient. It also rejects cycles within a template. Recursion passes through a checked call or application.

A `Fn` is a unary U32 to U32 closure. The target of bind must accept the captured U32 or Bool parameters followed by one U32 and return U32. A direct call may pass or return a function. The host interface accepts only scalar inputs and outputs. Captures are bounded to eight words and declared arity to sixteen arguments. A function value cannot contain arbitrary code or a host address. To branch recursively, select between closed functions before applying the chosen value. Producers already built into the graph remain strict. Selecting data produced by an unconditional recursive call does not suppress the call.

## Rewrites

A port has a direction, type, owner and position. A connection is legal exactly when the owners differ, directions oppose, types match and both endpoints are free. A pair enters the worklist when both connected ports are principal. Recheck both generational handles, reciprocal links and the principal positions when dispatching it.

| Active pair | Replacement |
| --- | --- |
| Value and copy | Two equal values on separate outgoing edges |
| Value and erase | Empty graph |
| Left input and binary agent | The right input becomes principal, preserving the captured operand |
| Last input and arithmetic continuation | A scalar of the checked result type |
| Guard and select | Rewire the chosen producer directly to the waiting result consumer. Attach an eraser to the other producer. |
| Value and bind or call | Accumulate arguments in order. After the last argument build the closure or install a fresh copy of the target graph. |
| Bool and branch | Accept up to fifteen more arguments and install only the selected target. |
| Closure and application | Expose the word argument, then install the captured target with its full tuple |
| Scalar and external output | Record the answer and continue until all remaining work has drained |

The transition from one waiting operand to the next reuses a gate slot under exclusive access. This represents a continuation with one fewer auxiliary input. The old principal port is disconnected. A previously connected value at the promoted port becomes a new active pair. Outputs remain attached until the rule replaces them. A new graph never reuses wire ids as ambient global names. Local ids are interpreted in a fresh vector of endpoints.

## Ownership and completion

A request owns one bounded node arena and one bounded FIFO. Internal references carry region, slot and generation. Wires are non-owning. Closure environments hold values and a definition index only. Removing a value or completed gate returns its slot immediately to its arena. Before expanding a call, check the required node count against the remaining capacity. Each install, connection, cut and enqueue must succeed, otherwise abort the private request and drop both regions. No partial answer or raw handle escapes that failure path. See [region ownership](ownership.md) for release and generation semantics.

There is no host recursion in the reducer. Each external invocation sets a bound on nodes and a bound on principal interactions. Every iteration consumes one pair and one unit of fuel. Exhaustion of either budget is an explicit error. A completed request must have exactly one result, no queued pairs and no live nodes. A stuck graph or an answer with residual work is a failure. These operational conditions do not prove termination of an unrestricted recursive program.

The proof boundary includes symmetry and exclusivity of wiring, unique partners for active principals, single consumption, typed scalar and closure operations, valid call arguments and a decreasing fuel counter. Graph mutation and its translation from assembly still require tests covering malformed requests, preconnected auxiliary operands, nested branch selection, repeated closure use, mutual recursion, bounded exhaustion, cancellation by failure and deterministic reuse of slots.

## Source lowering

The source front end supplies a list of single-assignment expressions per definition. Count every occurrence of every previously defined value, including the final return. A zero count inserts an erase agent. A count of one needs no extra agent. For larger counts, repeatedly copy the rightmost live wire, assigning the left result to the next occurrence. Keep the final right result for the final occurrence. This produces exactly the required number of leaves. Each leaf holds the original atom, including any checked closure environment. Explicit fan-out and the order of caller arguments are deterministic. Validate all emitted text through the same closed assembly checker before publishing either form. Preserve the original bound on assembly bytes and work.

Use a dedicated branch interaction for a source conditional with free variables. Lift each arm to a definition expecting the same tuple of live values and returning the same type. The tuple may include function arguments. The guard and tuple are evaluated eagerly. The interaction installs exactly one arm graph after validating the guard. Its other target is a declaration index with no runtime agent. This avoids speculatively evaluating a recursive branch while keeping the strict semantics of select for graph producers. The principal Boolean leaves room for fifteen tuple elements under the arity limit.

Default requests allow 1,048,576 interactions and 8,192 live nodes. A caller may set budgets up to 67,108,864 interactions and 65,536 live nodes. Entry, arguments, constants, implicit triggers and the output gate count toward peak occupancy. An interaction can install a full template. Time per interaction varies with that template and is bounded by its fit in the node arena. A node budget counts slots, while port arrays, continuation storage, checked definitions and the pending queue consume additional memory.
