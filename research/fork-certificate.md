# Certifying the order of independent calls

A recursive net has a finite set of templates and potentially unbounded executions. Certify the **local** transformation once per reachable template. Existing [fork rules](../proof/Fork.lean) give the semantic effect of a legal swap. The [recursion model](../proof/RecursiveGpu.lean) separately handles arbitrary cuts of a completed tree. A missing link is evidence that the calls in a particular plan satisfy the premises of the swap rule.

## Obligations

Use the [dependence conditions for parallel execution](https://doi.org/10.1109/PGEC.1966.264565). Give each action its original reads, writes and operation descriptor, including branch targets and guard. Keep both outputs of a copy. Allocate each output once and require that every input has already been defined. Tag each action with its phase in the scheduler. The three phases are initialization, children and join. An earlier action and a later action need disjoint outputs and no cross read of an output whenever their phases are reversed or both are children. This allows reads of shared immutable inputs. Every other pair retains relative order.

Given unique, forward-allocated wires, a stream check can record the writer phase for each wire. Check reads against that phase, and check each action against the proposed plan. Both branches of a lifted choice must be available, even though a particular invocation takes only one. A call result feeding another call through a copy or an arithmetic operation must be rejected. The CPU can always use its original queue if this test fails. An explicit CUDA request for an unsupported template must report the refusal.

## Independent replay

Lean can verify the pairwise test directly over the concrete finite action list, without relying on the implementation of the stream check. Compare all three sequences in the proposed plan with stable filters of the source order. For every initial wire state and every deterministic interpretation of these operations, prove that moving an operation before all crossed producers preserves the final state. Then use induction on permutations to show that the children can finish in any order. The join still reads the original result wires. The interpretation may stand for completed recursive calls, and a different value can be assigned to every wire. This excludes side effects outside declared outputs and places no totality assumption on a recursive net in general.

Test the boundary with direct and indirect dependencies, higher-order calls, lifted guards, skipped arms, exchanged return wires, duplicate destinations, noncommutative joins and simultaneous requests to emit several products. The parser, construction of the action descriptors, code generators, machine instructions and operating system schedulers remain in the trusted boundary. A successful replay certifies order independence, without asserting termination, resource availability, speedup or a postcondition supplied by the user.

## Using TENET

The [example](../examples/recursive_net.sator) combines the answers of two recursive calls by subtraction. The two children can complete in either order. Swapping the operands of the subtraction would change the answer.

```sh
tenet prove examples/recursive_net.sator
sator run examples/recursive_net.sator --verified -- 8 7
opera build examples/recursive_net.sator --verified -o tree
opera build examples/recursive_net.sator --verified --target cuda -o tree_gpu
```

Both ordinary and verified execution check all reachable templates against their original reads, writes and call descriptors before parallel dispatch. Ordinary CPU execution can fall back to FIFO. An explicit `--verified` request for a fork requires two independent calls in at least one reachable template. It adds an independent Lean 4.36.0 replay and fails if the certificate is unavailable. A verified CPU fork cannot be combined with the FIFO controls `--steps`, `--nodes`, `--stats` or `--no-opt`. The CUDA scheduler has its own resource limits and allows explicit `--steps` and `--nodes`. Unsupported CUDA templates are rejected.

Use `tenet lean examples/recursive_net.sator` to inspect the script without running Lean. The same checks accept linked `.sasm` net modules. A project can request proof, native CPU code and PTX in one build. In a `sator.sator` next to the example, write the following.

```crystal
build do
  name "tree"
  source "recursive_net.sator"
  verify
  emit :binary, :ptx, :proof
end
```

The [replay theorem](../proof/ForkCertificate.lean) covers the exact operations from each template in the typed net. Each descriptor carries a phase, opcode, static operands, read wires and write wires. The opcodes 0 through 6 are literal, copy, erase, select, binary, call and conditional call. Static operands distinguish the literal kind and value, binary operation or original target identifiers. A conditional call consumes its guard before its other arguments. Plain CPU and GPU selection runs the linear check in Rust. Lean independently checks the crossing conditions over pairs and may require more resources on large templates. It runs once per build session, outside the executable.
