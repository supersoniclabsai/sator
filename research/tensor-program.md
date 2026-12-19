# Standalone GPU tensor programs

## Scope

A program wraps one checked SATOR tensor method in C11. The [driver generator](tensor-driver.md) already embeds a trusted, preassembled device image, validates its layout, checks the host buffers and launches the [ordered PTX stages](tensor-ptx.md). Reuse that complete wrapper, including its argument checks and cleanup. The program adds argument handling, input ownership, result formatting and a single output step. The device image must be assembled for the selected method and architecture. Checking its ELF header alone cannot establish provenance. The target needs a compatible driver and device. Runtime compilation and external tensor files are unnecessary.

The tensor frontend supplies one or more nonempty row-major matrices with a common element type. Its checked dimensions bound each matrix at 2^24 elements and the workspace at 2^26 elements. Up to 512 pointer slots include the result and any workspace. Allocate distinct host input, output and, when needed, scratch arrays. Give the driver its usual seven arguments, including the immutable lengths in declaration order. Preserve the requirement for a 64-bit little-endian host with IEEE binary32 or binary64 storage.

## Wire format

| Mode | Input | Successful standard output |
| --- | --- | --- |
| Text | One argument per declared tensor, including unused parameters. Commas separate elements of the entire flattened matrix. | Commas between columns and one LF at the end of every row including the last. |
| `--raw` alone | Standard input contains all matrices in declaration order with exact EOF after the final byte. | Only the result matrix. |

Raw words use four or eight bytes, least significant first, with no headers, length fields or padding. Transfer bytes directly into private storage on a compatible host. Inspect one additional byte after the expected input and distinguish clean EOF from a stream error. Put standard input in binary mode for raw input and standard output in binary mode for both protocols on Windows. The final device stage normalizes every NaN, including identity results. Canonical words are `0x7fc00000` and `0x7ff8000000000000`. All remaining words, including signed zeros, infinities and subnormals, retain their observable bits.

Text uses the C numeric locale. Trim space around fields, require a complete decimal token with optional sign, point and exponent or case-insensitive signed `inf`, `infinity` or `nan`. Reject empty fields, hexadecimal numbers, payload syntax, invalid suffixes and wrong element counts. Parse directly at the declared width with `strtof` or `strtod`. Decimal overflow and underflow follow the target width, including signed infinity and signed zero. Render finite values using nine or seventeen significant digits, sufficient to read back the original binary32 or binary64 under correct rounding. Print `NaN`, `inf` and `-inf` explicitly. Different round-tripping decimal spellings are permitted across hosts. The binary protocol supports exact byte comparisons. The C library, the initial C locale, round-to-nearest conversion and gradual underflow are host assumptions. See the C11 [floating conversion](https://en.cppreference.com/w/c/string/byte/strtof) and [formatted output](https://en.cppreference.com/w/c/io/fprintf) interfaces.

## Safety and proof obligations

[TensorProgram.lean](../proof/TensorProgram.lean) models the boundary under successful primitive reads, conversions and memory operations. The following obligations precede implementation.

* Prove the matrix reader accepts exactly a concatenation with the prescribed lengths. Recover each original matrix, reject both short input and trailing bytes, and preserve input order.
* Prove four-byte and eight-byte little-endian encoding round trips and exact payload length. Specialize the existing conditional [binary32](../proof/TensorBytes.lean) and [binary64](../proof/Tensor64.lean) output equalities to the actual raw bytes.
* Check row delimiters against the row-major index, and prove the allocation and append bounds. At most 32 bytes per text field include one comma or LF. Check each conversion fits before replacing its temporary terminator with that delimiter.
* Connect driver commit to output preparation. A failed input, allocation, transfer, kernel, synchronization, cleanup or formatting step must leave no output request. Retain the private result until all of these steps succeed.

The proofs concern framing, bounds, publication and the existing arithmetic models. They assume the standard library and CUDA calls satisfy their specifications. Compiler output, decimal library internals, physical hardware and operating-system behavior require separate validation. Write to standard output only after constructing the whole result. Report write, flush and close failures with a failing exit status. A stream can accept a prefix before failing and offers no general rollback. A consumer must check successful process exit before using the bytes.

## Validation plan

Compile generated sources under C11 with warnings treated as errors. Exercise argument counts, malformed fields, short and oversized raw streams, read and write errors, allocation failures, driver failure and canonical byte output. Use a compatible GPU for both widths, include multi-input and multi-stage methods, compare the entire output with independent expected values and CPU results, repeat runs for determinism, and run the memory checker. Verify that the executable still works when the source and build intermediates are absent.
