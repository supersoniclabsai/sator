# Deterministic archives for layout examples

## Stored ZIP profile

Use the [ZIP file format specification](https://pkware.cachefly.net/webdocs/casestudies/APPNOTE.TXT), sections 4.3 and 4.4. Each layout bundle is one single-disk ZIP with method zero (stored), no encryption, no data descriptors, no comments or extra fields. Use version 2.0, a DOS host identifier, time 00:00:00 and date 2026-01-01 (0x5c21). Integers are unsigned little-endian. Local file records and central directory records follow the calls to `zipFile` in the same order. With identical inputs every output byte is reproducible. The supplied CRC-32 is the [dataset byte recurrence](layout-dataset.md) and detects transmission errors.

`zipBegin(capacity)` reserves space for an encoded result up to 32 MiB. The in-memory representation uses one U32 per byte and 1,217 additional words of bookkeeping, including 64 slots of 19 words each. Slots store name length, size, CRC and up to 16 name bytes. The stored payloads are consecutive in the backing array. The final output of `zipEnd` is a second, exactly sized vector. A fully occupied 32 MiB bundle therefore needs roughly 256 MiB for these two arrays, plus input storage and runtime overhead.

For `zipFile(z,data,a,b,c,d)` each packed word contributes bytes from most significant to least significant, skipping zero bytes. For example, `"repo", "rt.j", "son", 0` encodes `report.json`. Require 1 to 16 characters from the ASCII letters, decimal digits, dash, underscore and dot. Exclude the special path components `.` and `..`. Compare names by exact bytes, with case preserved. This profile defines flat archive member names. An operating system can impose additional restrictions when extracting them.

The state accepts 1 through 64 nonempty byte arrays. Reject a non-byte word, duplicate name, malformed name or oversize request. Errors invalidate the entire bundle. `zipEnd` returns no bytes on failure, including an empty archive. Treat state as opaque and only pass the output of `zipBegin` to the other two functions.

## Record arithmetic and validation

Let `n` be the byte length of a name and `s` its file size. A local record occupies `30+n+s` bytes. A central directory record occupies `46+n` bytes. A final 22-byte end record records the central directory offset, length and entry count. Reserve `76+2*n+s` bytes per file plus the fixed 22. A one-character name with a one-byte payload requires a total of 101 bytes. Each file's relative offset is the sum of the preceding local record sizes, measured from the first byte of the ZIP. Every data interval ends before the central directory. Both offset and length stay well within the 32-bit fields.

[LayoutArchive.lean](../proof/LayoutArchive.lean) models little-endian round trips, name limits and path separators, the directory layout and capacity arithmetic. The implementation also needs binary interoperability tests. Decode with an independent ZIP reader and compare file order, CRC, sizes, timestamps, local offsets and contents. Test exact capacity, one byte too little, duplicate filenames spanning different word boundaries, invalid bytes and names, empty input, maximum file count and deterministic reruns.
