# Services, library boundaries and accelerator deployment

## Server programs

A network service needs long-lived state, a stream of requests, cancellation and fault isolation. Give request code an affine handle to a connection, a request-local arena, a deadline and explicit capabilities for resources it may use. A checked handler returns a typed response or a recoverable error. Byte strings, UTF-8 strings, records, tagged results, stream chunks and bounded collections need distinct layouts. Validate lengths before decoding or allocating. Enforce per-request limits on input bytes, active pairs, output bytes, parallelism and buffered state. Free an arena only when all borrowed slices and asynchronous operations have completed.

Keep network polling separate from compute-heavy reduction. [Tokio's scheduler](https://docs.rs/tokio/latest/tokio/runtime/index.html) states fairness with bounds on task counts and poll times. Each CPU worker must yield after bounded work. [Bounded channels](https://docs.rs/tokio/latest/tokio/sync/mpsc/index.html) provide backpressure. Prove that successful reservation plus enqueue cannot exceed capacity. No duplicate acknowledgement or resource release on timeout. Preserve partial writes and decoder state across cancellation. The [select documentation](https://docs.rs/tokio/latest/tokio/macro.select.html) explains why dropping an operation can lose progress.

Use explicit IO requests and completions with unique IDs. Retrying a pure computation is safe. Replaying a database transaction or a reply requires an idempotence contract. Serialize effects per connection. A cancellation first revokes publication rights and then waits for outstanding ownership transfers. Avoid sharing an allocator between untrusted requests without quotas. Propagate resource errors. Record bounded structured diagnostics without request secrets.

Use a tested HTTP implementation consistent with [RFC 9112](https://www.rfc-editor.org/rfc/rfc9112) and transport libraries for TLS. Track their trust boundary and supported protocol versions. A portable WebAssembly component can use [WASI HTTP](https://github.com/WebAssembly/WASI). A bare arithmetic module has no socket access. Verify request framing, streaming, concurrency, connection reuse, timeouts and overload recovery. Benchmark tail latency and resident memory with mixed AI inference, serialization and IO.

## Distribution and foreign libraries

Keep imports explicit at the source and link boundary. Resolve exported C names with versioned descriptions of argument order, widths, effects and ownership. A Rust adapter exports an extern C function at a stable name. Use integer words across a portable scalar ABI and check Boolean inputs at entry. Place buffers behind separate contracts with length, alignment, lifetime and aliasing rules. Refuse to infer a signature from the spelling of a symbol. No implicit search through the working directory. A trusted host chooses library locations. Do not claim purity, determinism or proof of a foreign function just because a signature resolves.

| Artifact | Binary requirements | Check |
| --- | --- | --- |
| Linux shared object | Position-independent code, [ELF dynamic tables](https://refspecs.linuxfoundation.org/elf/gabi4+/ch5.dynamic.html), explicit public symbol set and SONAME | Resolve by name from C and Rust, inspect dependencies and call with boundary values |
| Windows DLL | PE32+ export table, matching calling convention, optional import library for static clients | Load with the Windows loader and validate the exported addresses and calls |
| macOS dylib | [Mach-O](https://github.com/apple-oss-distributions/xnu/blob/main/EXTERNAL_HEADERS/mach-o/loader.h) MH_DYLIB, correct installation name and target architecture | Audit load commands and perform a native client call on macOS |
| Standalone executable | All required language runtime code inside the image | Run in a clean environment without a compiler, checking documented OS dependencies |

Generating an object for another OS establishes format evidence only. Cross-compilation alone cannot demonstrate that its loader, code signing policy or native calls work.

## CUDA

[NVIDIA's performance guide](https://docs.nvidia.com/cuda/cuda-c-best-practices-guide/index.html) relates throughput to memory coalescing, occupancy and arithmetic intensity. Pack independent requests by operator and shape. Store a batch of scalar arguments by column so adjacent lanes read adjacent words. Compute a global lane ID without wraparound. Guard every lane before dereferencing a short final batch. Derive buffer lengths checked on the host and require a disjoint output slice. Reuse only after a completion event. Record kernel latency separately from queuing, upload, JIT compilation and download.

Emit [PTX](https://docs.nvidia.com/cuda/parallel-thread-execution/index.html) with explicit types, predicate guards and address spaces. Map scalar nets to fused register operations. Use shared-memory tiling for dense matrix operators where it improves measured data reuse. Require uniform barriers even for edge tiles. A tensor-core path needs input dtype, tile shape, alignment, accumulation mode and an error contract. A CUDA backend must support explicit transfers on hardware without concurrent managed access. Cache modules by compiler, code hash, target compute capability and driver compatibility. Check [driver API](https://docs.nvidia.com/cuda/cuda-driver-api/group__CUDA__MODULE.html) errors at both launch and synchronization.

Validate PTX syntax with the assembler, compare hardware outputs to the reference and exercise nonmultiples of warp and block sizes, empty batches, mixed shapes, saturated queues and cancellation. Retain both successful and failed measurements. A software adapter does not establish a CUDA performance result.
