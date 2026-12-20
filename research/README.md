# SATOR research

These documents describe design decisions and the evidence required to support them. Open requirements remain open even when a narrower theorem or a test passes.

| Start with | Follow the implementation |
| --- | --- |
| [Language and verification](language.md) | [Project builds](build.md) · [Compiler interfaces](interfaces.md) · [Source checking](hir.md) · [Word widths](widths.md) |
| [Packages and unit tests](packages.md) | [AREPO](../src/cli/arepo.rs) · [Project model](../proof/Project.lean) · [Command tests](../tests/projects.rs) · [Dependency tests](../tests/dependencies.rs) |
| [Interaction nets](nets.md) | [Scheduling](mir.md) · [Ownership](ownership.md) · [Arena initialization](lazy-arena.md) · [Bit inference](inference.md) |
| [Recursive functions](net-hir.md) | [Dynamic reduction](dynamic.md) · [Storage reuse](net-reuse.md) · [Standalone binaries](dynamic-aot.md) |
| [Parallel recursion](recursive-parallel.md) | [Recognition](../proof/Fork.lean) · [CPU execution](../proof/ForkExecution.lean) · [GPU traversal](recursive-gpu.md) · [Ordered kernel trees](recursive-trees.md) |
| [Schedule certificates](fork-certificate.md) | [Independence and ordered joins](../proof/ForkCertificate.lean) · [Plan validation](../src/dynamic/fork/certificate.rs) |
| [Assembly](assembly.md) | [Linking](link.md) · [Register allocation](registers.md) · [Native objects](objects.md) |
| [Backend equivalence](byte-equivalence.md) | [Finite laws](truth-tables.md) · [WebAssembly bytes](wasm-bytes.md) · [Verilog and PTX text](text-bytes.md) · [C source](c-abi.md) |
| [Independent verification](independent-verification.md) | [Source replay](../proof/VerifySource.lean) · [Verdict](../proof/Verdict.lean) · [Standalone checker](../tools/verify.py) |
| [Dependent types](dependent-types.md) | [Dimensions and index proofs](../proof/DependentTypes.lean) · [Matrix indexing](../examples/matrix_index.sator) · [Dependent pairs](../examples/finite_pair.sator) · [GPU dimensions](gpu-dimensions.md) · [Row dot products](../examples/row_dot.sator) |
| [Indexed memory](indexed-memory.md) | [Dependent addresses and frame conditions](../proof/IndexedMemory.lean) · [Point updates](../examples/transfer.sator) · [Nested records](../examples/shift.sator) |
| [Parallel checked updates](indexed-schedule.md) | [Work limits](indexed-dispatch.md) · [Binary frames](indexed-bytes.md) · [Execution](../proof/IndexedExecution.lean) · [Measurements](../benchmarks/checked/README.md) |
| [Physical laws](physics.md) | [Physical proof model](../proof/Physics.lean) · [Capacitor](../examples/capacitor.sator) |
| [Native kernels](kernels.md) | [Type checking](kernel-hir.md) · [CPU work distribution](threading.md) · [Storage reuse](kernel-reuse.md) · [Tiling](kernel-tiles.md) |
| [Binary kernel output](kernel-output.md) | [Word encoding and chunk order](../proof/KernelOutput.lean) · [Native writer](../src/kernel/words.rs) · [CLI and executable tests](../tests/kernel_output.rs) |
| [Kernel byte streams](kernel-bytes.md) | [Input bounds and exclusive output](../proof/KernelBytes.lean) · [Source and layout files](../examples/tensor_engine/README.md) |
| [Wide values](kernel-wide.md) | [Binary64](binary64.md) · [64-bit words](../proof/KernelWide.lean) |
| [Signed and natural numbers](numeric-types.md) | [Signed words](../proof/SignedWords.lean) · [Natural arithmetic](natural-runtime.md) · [Induction](../proof/NaturalInduction.lean) · [WebAssembly](signed-wasm.md) · [GPU](signed-gpu.md) |
| [GPU word widths](gpu-word-width.md) | [Arithmetic and memory layouts](../benchmarks/word_width/README.md) · [SATOR workers](../benchmarks/word_width/workers.md) · [Carry and packing proofs](../proof/GpuWordWidth.lean) |
| [GPU execution](compute.md) | [Assembly and driver](gpu-assembly.md) · [Launch order](gpu-launch.md) · [Buffer ownership](gpu-flow.md) · [Scalar batches](scalar-gpu.md) |
| [CUDA workers](kernel-cuda.md) | [Worker PTX](worker-ptx.md) · [Native host](worker-host.md) · [Private memory](private-ptx.md) · [Independent updates](private-updates.md) |
| [CUDA storage](compact-buffers.md) | [Packed worker buffers](../proof/CompactBuffers.lean) · [Direct host downloads](host-download.md) · [Host loop bounds](host-ranges.md) |
| [Tensors](tensors.md) | [Binary32 results](tensor-bytes.md) · [Dense PTX](tensor-ptx.md) · [Host library](tensor-driver.md) |
| [Tensor engine](tensor-engine.md) | [Pipeline model](../proof/TensorEngine.lean) · [State transitions](tensor-transition.md) · [Digit selection](../proof/TensorDecision.lean) · [Replay](../examples/tensor_engine/review.lean) |
| [Source to cell RTL](layout-source.md) | [Logic synthesis](layout-logic.md) · [Row composition](layout-row.md) · [SATOR application](../examples/tensor_engine/chip.sator) |
| [Layout geometry](layout-geometry.md) | [Placement and timing](layout-timing.md) · [Faults and repair](layout-repair.md) · [Graph and image data](layout-dataset.md) · [Archive format](layout-archive.md) |
| [Tensor programs](tensor-native.md) | [CPU tiles](tensor-tiles.md) · [CPU measurements](tensor-native.md#cpu-measurements) · [CUDA executables](tensor-program.md) · [WebAssembly](tensor-wasm.md) · [Agreement under strict arithmetic](../proof/TensorPortable.lean) |
| [Applications](services.md) | [HTTP boundary](backend.md) · [Standalone services](service-build.md) · [Connection queues and cancellation](service-admission.md) · [C and Rust interoperability](interop.md) |

## Evidence policy

Before coding a capability record its scope, mathematical semantics, preconditions and failure cases. Check the corresponding Lean proofs first. Keep the specification, executable implementation, translation validation and physical measurements distinct. Report tested targets, assumptions and missing evidence. Never promote a statement about a formal model into a guarantee for unverified bytes.

A verification run must fail on a missing obligation, a newly trusted axiom, an unsolved goal or the wrong contract. Test rejected inputs alongside success cases. Check memory misuse, nontermination and exhaustion at each untrusted boundary. Cover source, serialized objects, callbacks and generated outputs. Revalidate final artifacts independently in their actual target environment.

## Performance protocol

Compare the same algorithm on identical inputs, word widths, precisions and output checks. Pin compiler revisions, flags, target features, worker counts, processor affinity, device, OS and machine load. Include cold compilation, warm incremental time, startup, throughput, memory high-water mark, binary size and proof time as separate metrics. Retain per-run measurements, failures and outliers. Interleave the order of runs, warm each implementation, repeat across independent inputs and report medians and dispersion. Repeat near ties on an idle system. Measure device transfers and synchronization explicitly.

Include recursive calls, tree and graph processing, sorting, pathfinding, matrix operations, symbolic proof checking and circuit evaluation. Separate program time from compiler time. Verify an independent checksum before accepting a timing. Keep a scalar baseline and an unfused reducer. A smaller number of dispatches alone does not establish a wall-clock improvement. Report per-workload results and avoid a universal speed or security claim from a finite suite.
