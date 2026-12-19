# Parallel recursive nets on a GPU

## A single input can expose parallel work

Multiple calls to a method are useful when the input is already a batch. Here there is one call. A checked activation may construct several independent calls with different arguments and then consume their answers in an arbitrary expression. A comparison can choose a single arm before constructing its child arguments. A compiler must preserve that choice, duplicate work when a child occurs twice, run calls whose results are erased, and distinguish left from right at a subtraction.

Start from the checked [recursive assembly](dynamic.md) and the same frame plan as the CPU. Each frame has an ordered pure prefix, a list of independent call sites, a pure continuation and a result wire. A site can use a Boolean to choose one of two signatures that agree. Admit scalar `U32` and `Bool` bodies, including mutual calls. Reject higher-order paths and edges from one child's result to another child's inputs in a single frame. A strict scalar selection still evaluates both producers. The lifted arms of an `if` are guarded calls and only one child exists. The planner checks the dependency restriction on all transitively reachable bodies.

The [CUDA programming guide](https://docs.nvidia.com/cuda/cuda-c-programming-guide/) requires thread blocks to be independently schedulable. A waiting parent that occupies a GPU lane while waiting for another block can deadlock. A breadth-first materialization of the entire tree can consume exponential space. The compiler instead emits three PTX entries for a bounded initial expansion, independent subtree traversals and reverse-order joins. All use the same program-specific scalar operations. Only the terminal phase of a subtree returns a value to the parent phase.

## Schedule and storage

1. A single device record holds the entry arguments. An opening launch assigns one lane to each current record. A call-free frame returns its answer. A frame with children reserves one contiguous interval of the next layer with a single device atomic addition. Its lane writes the selected definition index and actual arguments to each slot, in source order. The parent keeps the interval base. Different ranges may arrive in either order.
2. The host sees counts and status words at a stream boundary. It stops opening before the next layer could exceed the byte or node budget, at a fixed depth bound, or when a useful frontier has been reached. The frontier kernel assigns one lane per remaining root. Every lane uses an explicit depth-first stack, storing a program counter, arguments and ordered child results. The parent counter increases before descent and identifies the exact child slot to fill upon return. Recomputing the pure prefix after descent cannot trigger a call. No device thread waits for work assigned to another block.
3. After the frontier finishes, each reverse launch reads one parent layer and its completed child layer. It repeats the pure prefix, loads answers by child index and evaluates the remaining operations. A frame with no children retains its earlier answer. The driver downloads the root word after the ordered stream and all validation checks succeed. The host performs no part of the recurrence.

A field occupies a plane of 32-bit words. Opening writes to distinct slots in a new layer. Joining reads that layer after a launch boundary. At stack depth d, lane i in a frontier of n lanes uses slot d × n + i. Siblings never share an active slot. A returning child writes into its own parent's record and does not touch any other lane. Definition identifiers, instruction names and field offsets come from the compiler. No source text enters a PTX symbol or a C++ expression.

## Resource accounting and trust boundary

A successfully completed activation consumes the interaction charge of its checked template, including the selected branch gate, copies, erasures, argument promotions and implicit ticks. The count for the root output is one. A global counter debits each definition exactly once on entry. A failed debit aborts that lane, sets a sticky failure flag and forbids publication of any answer. A resumed continuation consumes no additional template charge. Repeated physical evaluations of pure arithmetic may cost extra instructions. These are separate from the logical interaction count.

Reserve one node for the output, retain the charges of all opened frames and split the remaining node capacity evenly among frontier lanes. Each lane charges the current path and reclaims a frame on return. The upper bound on the number of stack slots follows from the positive node cost of every frame. This deterministic schedule can run out of capacity on a tree that fits a different evaluation order. Report the error and allow the caller to increase `--nodes` within the runtime limit. A node is a logical accounting unit. The compiled continuation storage, metadata and driver memory have separate byte costs.

The corresponding [Lean development](../proof/RecursiveGpu.lean) models a query as a definition and its scalar inputs. It treats the pure prefix, selected child requests, ordered suffix, node count and interaction charge as given functions of that query. A finite derivation includes every child. Prove that successful subtree evaluation and expansion with joins yield the same answer and interaction count as sequential recursion, independently of sibling placement. Check the allocation arithmetic, program counter, stack separation and charge conditions separately. The model assumes valid plans, faithful scalar operations, linearizable atomic reservations and ordered kernel completion. It does not establish compilation of arbitrary CUDA, driver behavior or physical execution.

Use the [PTX instruction reference](https://docs.nvidia.com/cuda/parallel-thread-execution/) for unsigned arithmetic, set predicates, global loads, stores, atomics and active masks. The driver loads one trusted native image using the [CUDA Driver API](https://docs.nvidia.com/cuda/cuda-driver-api/). The executable owns the allocations and stream, balances the primary context retain and release, and checks cleanup before printing a value. Do not run untrusted binary images as compiler inputs.

## Limits and observability

The [shared planner](../src/dynamic/fork.rs) admits at most 64 reachable definitions with 4,096 actions in total. Each definition can use up to 16 scalar parameters, 16 independent call sites and 1,024 wires. A recursive GPU build accepts up to 65,536 nodes and 67,108,864 interactions. The device record store occupies `4 × nodes × (3 + arity + fanout)` bytes. Both arity and fanout are maxima over the reachable definitions. At the largest limits the store uses 8.75 MiB. The counters occupy another 32 bytes. CUDA allocates additional memory for the module, context and stream.

The [driver](../src/dynamic/gpu/host.cuh) stops widening at 24 layers or once the current layer has at least 512 roots. It also stops if opening that layer could leave less than 24 maximum-size stack frames for each new root at the maximum fanout. A small tree can finish during opening, with no separate subtree launch.

Set `ROTAS_NET_GPU_STATS=1` when running the executable to print the following measurements on standard error.

| Field | Meaning |
| --- | --- |
| `layers` | Number of parent layers joined after expansion |
| `frontier` | Number of independently completed subtree roots |
| `warp_active` | Largest population of a PTX `activemask` observed at subtree entry, after excluding padding threads |
| `sms_at_least` | Count of distinct streaming multiprocessor IDs modulo 32 observed at those entries |
| `calls` | Activated definitions, including the entry and lifted branches |
| `steps` | Logical interaction charge, including the final output |

Different multiprocessors can report the same residue. The field gives a lower bound on how many participated. It cannot establish simultaneous execution across multiprocessors.

## Reproduce the device checks

Use the [GPU build prerequisites](../README.md#direct-gpu-assembly) and a compatible device. For another supported architecture, pass its name with `--arch`. Omit `--sanitize` if NVIDIA Compute Sanitizer is unavailable.

```sh
cargo build --locked --bin sator
python3 tools/check_recursive_gpu.py target/debug/sator --arch sm_75 --sanitize
```

The [test](../tools/check_recursive_gpu.py) checks that the executable contains the assembled image. It compares 13 small calls against the FIFO graph reducer for results, call counts and interaction charges. Four larger inputs each run three times against independent Python implementations. The test also exercises exact and insufficient budgets, invalid arguments, a divergent branch behind a guard and compile-time rejection of dependent calls and function values.

One run on a Tesla T4 with 65,536 nodes produced these measurements. The mixed binary tree uses distinct seeds for its left and right children. The ternary tree joins three unequal subtrees with subtraction, multiplication and XOR.

| Single input | Result | Frontier roots | Largest active warp | Calls | Steps |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fibonacci, 22 | 17711 | 256 | 32 | 114626 | 544470 |
| Mixed binary tree, depth 13, seed 4294967295 | 2177876647 | 64 | 32 | 32766 | 384992 |
| Ternary tree, depth 8, seed 42 | 2366820682 | 81 | 32 | 19682 | 177128 |
| Fibonacci parity, 18 | 0 | 256 | 32 | 16722 | 87788 |

Compute Sanitizer reported zero errors with both `memcheck` and `initcheck` for Fibonacci and the mixed binary tree. These checks cover the measured inputs and the assembled programs used for this run.
