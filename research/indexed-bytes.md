# Binary frames for checked procedures

A command line is a poor place to transport an entire indexed store. [CreateProcessW](https://learn.microsoft.com/en-us/windows/win32/api/processthreadsapi/nf-processthreadsapi-createprocessw) limits the command line to 32,767 UTF-16 code units including its terminator. A single call can hold over a million cells. Give the native program a `--raw` mode with one request on standard input and one response on standard output. Keep the decimal interface unchanged.

## Wire order

The [checked signature](indexed-memory.md) determines the layout. Use unsigned little-endian words with no alignment gaps, tags or record delimiters. A U32 occupies four bytes and a U64 occupies eight. Rust supplies explicit [little-endian reads](https://doc.rust-lang.org/std/primitive.u32.html#method.from_le_bytes) and [little-endian writes](https://doc.rust-lang.org/std/primitive.u64.html#method.to_le_bytes) independent of the host layout.

1. Read the leading row count `n` as U32.
2. Visit all remaining parameters in declaration order. A scalar consumes one word at its declared width. A `Fin(n)` or `Ptr(region)` consumes one U32 row position. Its region, when restricted, comes from the signature.
3. A `Vec` or `MutVec` consumes its complete sequence of `n` rows before the next parameter. Within each row flatten nested records in declaration order. A U64 followed by a U32 consumes twelve bytes per row.
4. Require EOF immediately after the last parameter. On success emit every `MutVec` in declaration order, using the same row and field order. Include unchanged fields. Omit the length, indices, scalars and read-only regions. No extra newline is allowed.

At `n = 0` each region contributes zero bytes and scalars retain their usual width. Any index makes that request invalid. An empty successful response is distinguished from rejection by the process exit status.

## Validation and bounds

The parser assigns each scalar field a distinct column in a rectangular store. Take the column count `K` from the checked layout, with `1 ≤ K ≤ 64`. Reject arithmetic overflow and `n × K > 1,048,576` before allocating regions or expanding row traversals. A runtime can stream directly into the private store. The lists of logical field positions in the proof describe byte order and need no allocation in an executable.

At most 47 parameters follow the length and at least one is mutable storage. This leaves at most 46 indices or scalars. The maximum request size is `4 + 46 × 8 + 1,048,576 × 8 = 8,388,980` bytes. The response occupies at most 8,388,608 bytes. Exact lengths use the sum of the actual word widths. These are wire limits. They exclude the program, IO buffers, allocator overhead and thread stacks.

Use [exact reads](https://doc.rust-lang.org/std/io/trait.Read.html#method.read_exact) and check for any extra byte, treating IO errors as failures. Validate all positions against `n`, including unused parameters. Equal positions are legal unless the procedure's preconditions exclude them. Check those preconditions before executing any update. On validation failure leave the procedure state unchanged and emit no result. After successful execution use [complete writes](https://doc.rust-lang.org/std/io/trait.Write.html#method.write_all) and check the final flush. A failed device write may already have delivered part of a response.

## Proof boundary and tests

[IndexedBytes.lean](../proof/IndexedBytes.lean) models finite byte lists, checked column descriptors, a precondition predicate and a guarded transition. Prove little-endian inverses, exact decoding of mixed fields, rejection of short or long frames and the input and output bounds. Project output fields from the [row model](../proof/IndexedMemory.lean) at their declared widths. Equal final rows must yield equal response bytes even if two schedules traverse the rows in different orders.

Assume the checked signature, pointer origins, mapping from parameter positions to fields and translation of preconditions are correct. Execution of Rust, OS streams, allocation and worker scheduling are outside the codec proof. Test independent byte fixtures for mixed widths, interleaved scalars and regions, aliased indices, zero rows, size limits, partial words, trailing bytes and outputs ending in `00`, `0a` or `ff`. Compare serial and parallel execution on a request larger than the command-line limit.
