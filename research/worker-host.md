# Native host for direct worker assembly

The standalone host embeds one [assembled image](gpu-assembly.md) covering every reachable worker and the modular reduction entry. Compile as C++17 with strict host floating-point arithmetic, CUDA Driver API headers and the driver library. Device compilation has already finished. The host never requests runtime translation. The binary assumes a 64-bit little-endian host with IEEE binary32 support, gradual underflow and round-to-nearest-even.

Only a trusted assembler output associated with the selected entry and target can be embedded. The assembly path checks the 4096-byte parameter limit and binds the source to the native image. At embedding, check the CUDA ELF layouts, a minimum SM of 70 and a maximum native file size of 32 MiB. ELF metadata alone cannot verify instruction behavior.

## Driver lifetime

A closed program has one host thread. On its first nonempty dispatch, initialize the driver, retain the primary context of logical CUDA device zero and push it on the current stack. Read the block, warp and grid limits once. Load the native module once and resolve each requested function on first use. An empty range produces an empty map or zero sum without a launch. Lazy initialization keeps untaken branches and zero-length dispatches free of device setup.

Use one default stream for synchronous host copies, device clears and launches. The [driver synchronization contract](https://docs.nvidia.com/cuda/cuda-driver-api/api-sync-behavior.html) allows a pageable host upload to complete staging before DMA completes. Its following kernel observes the upload through stream order. The synchronous status download waits for earlier work on the same stream. This standalone program has no other submitters. Do not use this lifetime policy as a shared library interface for concurrent callers.

Each device buffer has one movable owner. An immutable view is valid only while its owner lives. Register potentially outstanding work before submission. A successful synchronous download finishes the preceding stream operations. On an exception, attempt to synchronize pending work before freeing any storage. Record cleanup errors without throwing from destructors. Unload the module, pop the pushed context and release the retained primary reference in reverse acquisition order. Never reset the application context. A failing driver can prevent cleanup itself from succeeding. Such errors also suppress the answer.

## Parameters

Use [cuLaunchKernel](https://docs.nvidia.com/cuda/cuda-driver-api/group__CUDA__EXEC.html) with an array of pointers to individual argument values. Their storage stays live during the call. The driver copies parameter values according to the compiled kernel metadata. Every grid has one axis, blocks of 128 threads and zero dynamic shared memory. The grid extent is the logical count rounded up in groups of 128. The status word starts at zero and includes all active worker errors through an unsigned atomic maximum.

| Worker parameter group | Order and representation |
| --- | --- |
| Header | Lane count as a 32-bit word, output and status addresses as two 64-bit words |
| Scalar | One 32-bit argument per value, preserving binary32 bits |
| Tuple | Visit members recursively in declaration order and pass each scalar separately |
| Array | A 64-bit address followed by three 32-bit arguments for count, width and plane layout |
| External storage | One 64-bit address per planned pool, in declaration order |

Host arrays of scalars or standard-layout tuples contain consecutive four-byte fields. Compile-time checks require a trivially copyable representation of the exact field count. Nested unsigned arrays require equal row lengths, checked dimensions and a contiguous upload. The host layout uses a zero plane flag and offset `index * width + field`. Results on the device use a one plane flag and offset `field * count + index`. Both shapes retain the exact number of logical items. For single-field arrays the two formulas coincide.

The [residency analysis](gpu-flow.md) also applies to immutable tuples and floating-point results. A borrower of a retained value receives the original device address, count, width and plane flag. Swapping two owners transfers the shape and storage together. A host use forces reconstruction in the source order. Host-visible floating-point observations retain canonical NaNs. The worker status must be zero before an owner can escape to another launch or a host download.

The sum worker produces one unsigned word per lane. Below 4096 values, download the words and add in order. For larger ranges, clear a device accumulator and launch `st_reduce` with the data address, count and accumulator address. The [reduction argument](gpu-flow.md) requires padding with zeros, modular addition and exactly one contribution per live lane. On success print one unsigned decimal word followed by a single line feed. A computation error or cleanup error is reported on the diagnostic stream before any answer is printed. An operating-system output failure can still interrupt the final write.

## Verification

[WorkerHost.lean](../proof/WorkerHost.lean) models the trusted image, argument translation, both array layouts, bounded offsets, the reduction choice, status gating and resource cleanup before publication. It builds on [KernelCuda.lean](../proof/KernelCuda.lean), [DeviceFlow.lean](../proof/DeviceFlow.lean) and [GpuImage.lean](../proof/GpuImage.lean). It assumes correct frontend classification and compilation, correct lifetime decisions and successful driver calls with their documented effects. Compile against the actual CUDA headers. Check argument order, captured bit patterns, lazy initialization, statuses, balanced releases and exact output with a CPU driver substitute. Validate native instructions independently on matching hardware.
