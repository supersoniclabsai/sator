# Embedding one tensor device image in a C library

The [GPU assembly pipeline](gpu-assembly.md) associates each trusted native object with its requested SM and the exact [checked tensor PTX](tensor-ptx.md). A library contains the resulting object once as a C11 byte array aligned to 16 bytes. The CUDA driver receives that array via `cuModuleLoadData`. There is no runtime assembly request, PTX fallback or file lookup. The compiler checks the same two ELF layouts as the assembly pipeline, a minimum target of SM 70 and a 32 MiB embedding limit. This structural test cannot authenticate a binary or prove that the instructions implement a particular method. Only supply a trusted assembler result from this method and target. The assembler, linker and installed driver remain trusted.

## Calling contract

Use the same seven host arguments and the same exported name as the checked C tensor path. Build the C11 source against the CUDA Driver API headers and link the driver library. The host must be 64-bit little-endian with IEEE binary32 storage. All counts refer to elements. A call is synchronous. A successful result contains the strict output words, including the uniform NaN encoding specified in the tensor contract.

| Argument | Caller responsibility |
| --- | --- |
| Input pointers, lengths, count | Supply one immutable readable array for each declared input, in order, with the exact declared length. Read-only inputs may coincide. |
| Output pointer and count | Supply exactly the declared output length, writable and separate from every input and from the argument tables. |
| Scratch pointer and count | Preserve the host workspace contract. Supply at least the required length when nonzero, disjoint from the other regions. The device uses private scratch storage and the call leaves host scratch unchanged. |

The wrapper checks integer address ranges, alignment, counts and overlap before a driver operation. The caller guarantees that all pointer values, argument tables and declared regions exist, have the correct lifetime, and are free of concurrent mutation during the call. Numerical checks cannot establish those facts. Return zero on success, −1 for malformed arguments, −2 for overlap, −3 for a failed private host allocation, or a positive CUDA driver error code. A failure leaves the host output unchanged. This guarantee does not make concurrent reads of the final copy safe.

## Ownership and transfers

On the calling thread, retain the primary context of CUDA device ordinal zero, push it, then create a private nonblocking stream. The [primary context API](https://docs.nvidia.com/cuda/cuda-driver-api/group__CUDA__PRIMARY__CTX.html) permits sharing with applications using the CUDA runtime. The [context stack API](https://docs.nvidia.com/cuda/cuda-driver-api/group__CUDA__CTX.html) permits restoring the caller's current context without a reset. A successful push requires a matching pop. A successful retain requires a matching release. The wrapper does not keep a process-wide context reference. Reuse across calls depends on another live owner of the primary context.

Use a single device allocation for the argument regions. Round each region's byte count up to a multiple of 128 to preserve aligned row starts where the row pitch allows it. The checked source shapes and parameter area bound the allocation to less than 2^36 bytes. The host staging area is pinned with the [driver memory API](https://docs.nvidia.com/cuda/cuda-driver-api/group__CUDA__MEM.html). Its size is the larger of total input bytes and result bytes, capped at 64 MiB. This bound fits any individual input or result. Copy only live input bytes. Pack consecutive host input snapshots in disjoint staging regions. Before reusing the staging area for a new group of inputs, synchronize the private stream. Earlier submissions finish reading those bytes before CPU writes resume.

Submit transfers and [kernel launches](https://docs.nvidia.com/cuda/cuda-driver-api/group__CUDA__EXEC.html) on that same stream. The launches reuse a fixed array of device addresses in declaration order. The last launch writes directly into the device output. Its download can reuse the beginning of the staging area because stream order places the download after all uploads and kernel execution. Synchronize before reading the pinned area. Copy the result to a private ordinary allocation and release the CUDA resources before copying to the caller's output.

Attempt to drain outstanding work and unwind only successfully acquired resources in reverse order. Record the first failure while attempting every remaining cleanup. A failed driver cleanup precludes publication. A driver error can itself prevent resource restoration. The host may need to discard the affected context according to the driver error. The library never resets a shared context.

## Validation

[TensorDriver.lean](../proof/TensorDriver.lean) checks the native-image condition, driver allocation bounds, aligned nonoverlapping regions, reuse of staging storage, reverse release and the conditions for publishing a result. The model assumes that a successful synchronization finishes all earlier operations, and that a successful driver call satisfies its documented contract. It does not prove C compilation or CUDA execution. Compile with actual CUDA headers. Use a CPU driver substitute to inject failures at every acquisition, copy, submission, synchronization and cleanup call. Verify unchanged destination bytes and balanced cleanup attempts. Test native execution separately on a compatible device against the complete ordered CPU output.
