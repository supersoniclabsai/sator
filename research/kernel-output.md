# Streaming a native kernel result

An image, volume or sampled signal may contain more than one word. A checksum hides the locations of changes and cannot reconstruct the output. Return a dense vector to the caller. A native kernel entry may accept scalar arguments and return an owned, one-dimensional vector of U32, U64, I32 or I64. [Signed integers](numeric-types.md) use the same little-endian bytes as their two's complement bit patterns. Length-indexed vectors use the same physical representation. Other element types need an explicit representation choice. Use `bits` and `bits64` for the [existing floating-point observation policy](binary64.md).

## Representation and publication

Select the binary interface by passing `--raw` before any scalar arguments to the executable. Reject missing mode, missing arguments, extra arguments and out-of-range dependent arguments before calling the kernel. The kernel completes before the first byte is sent. Use no count, padding, newline or status header. The caller obtains the length from the application protocol. Return zero bytes for an empty vector. Standard error stays separate from the byte stream.

Use [to_le_bytes](https://doc.rust-lang.org/std/primitive.u32.html#method.to_le_bytes) on each word. The low eight bits of a U32 go to the first byte. Four channels packed as `red | (green << 8) | (blue << 16) | (alpha << 24)` therefore arrive in RGBA order. The [raw video demuxer](https://ffmpeg.org/ffmpeg-formats.html#rawvideo) requires the width, height, pixel format and rate separately. Applications must check that image dimensions and their product fit the declared count before rendering.

The output routine takes an immutable slice and uses a fixed 32 KiB buffer. Process consecutive [chunks](https://doc.rust-lang.org/std/primitive.slice.html#method.chunks) in vector order and issue [complete writes](https://doc.rust-lang.org/std/io/trait.Write.html#method.write_all) of the occupied prefix, including a short final chunk. Check the final flush. The consuming process must check the exit code as a failed device write can leave a partial result. Keep stdout binary through the native command runner. Never try to validate a sequence of arbitrary bytes as a UTF-8 string.

## Verification plan

Build on [word transport](../proof/KernelWide.lean) and [ordered maps](../proof/Kernel.lean). Prove that every observed word decodes to the same bits, the total length is exactly the element width times the count, and any consecutive chunk partition yields the original stream. Include a four-channel round trip and a bound on every buffer offset. A successful parallel map returns the same stream as visiting the same indices sequentially when the per-index function agrees. This claim assumes successful evaluation, the stated element order and successful writes. It leaves user arithmetic, the source translator, the Rust compiler, I/O and display outside the proof.

Test an empty result, one element, both sides of block boundaries, dependent bounds, multiple thread counts, high bits, trailing zero bytes, final line-feed bytes, invalid arguments, and the ordinary scalar and compiler-stage drivers. Compare the direct executable and CLI against an independent byte sequence.
