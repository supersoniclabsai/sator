# File arguments and byte results for native kernels

Applications that read and produce a binary format need the exact bytes, including
zero, high bits and a possible final line feed. Keep file access in the native
command driver. A kernel receives borrowed slices or file handles and returns ordinary data.
The source program cannot select a path or open a file through this interface.

## Invocation

For an entry `main(src: Array(U32), n: U32): Array(U32)` these commands read the
same input and pass the same arguments to the kernel.

```sh
sator run job.sator -- --bytes -o result.bin input.bin 123
sator build job.sator -o job
./job --bytes input.bin 123
./job --raw input.bin 123
```

Each plain `Array(U32)` or `Array(U8)` parameter consumes one regular file path
in declaration order. The former expands each byte to a word. The latter stores
one byte per element.
Empty files are valid. Scalar arguments retain their existing syntax, including
checks for `Fin(len(src))` after all inputs are bound. Reject dependent array
parameters, writable views, nested arrays and other element types. Entries
returning a scalar keep their text interface.

Plain `Array(U32)` and `Array(U8)` results offer `--bytes`. Each word must be in
`0...256`. The empty result signals application rejection. An empty result or an
out-of-range word gives a nonzero exit status with no payload. Successful results
contain exactly one byte per word in order, with no prefix or added newline.
The [existing --raw interface](kernel-output.md) preserves full little-endian
words and permits an empty result. Length-indexed vectors keep that interface.

## Native byte windows

```text
kernel def main(f: File, off: U64, n: U32): Array(U8)
  return File.read_at(f, off, n)
end
```

For example, `./job --raw book.txt 40000 1024` returns 1,024 bytes from
zero-based byte offset 40,000. A `File` parameter opens a regular file once,
without loading its contents. It can be passed to helpers and ROTAS workers.
Reads on a shared handle serialize the seek and exact read. Offsets accept
`U32` or `U64`. The `U32` length is limited to 32 MiB per call, even for a
larger file. An empty window at EOF is valid. Any range beyond EOF or a read
failure terminates the command before publication. Keep inputs stable while
the kernel runs. There is no snapshot or cumulative allocation limit.

`buffer(n, U8(0))` creates a packed local array. Use `U32(x)` to widen a byte
for arithmetic and `U8(word)` to keep the low eight bits of a `U32`. For
`Array(U8)`, raw output uses one byte per element and permits an empty array.
These additions target the native CPU backend and are outside the Lean model below.

## Admission and publication

Limit each whole-file array input to 32 MiB. Confirm the opened file is regular, check its
declared length before allocation and reserve space for all widened words
fallibly. Read exactly the declared bytes in bounded blocks and require EOF on
the next byte. A short read, growth or read error fails the call. One accepted
argument therefore holds at most 2²⁵ words, or 128 MiB of widened data (32 MiB packed). This
is a per-file limit. Multiple arguments and kernel allocations also consume memory.

Use stdout by default. Only `--bytes -o NEW_FILE` selects an output path. Validate
every result word and the nonempty condition before opening the output or
writing any bytes. Use [exclusive creation](https://doc.rust-lang.org/std/fs/struct.OpenOptions.html#method.create_new)
so an existing file, link or input cannot be overwritten. Request owner-only
permissions on Unix. Write consecutive blocks of up to 32 KiB and check the
final flush. Report errors on stderr. Check the process status before consuming
any result because an I/O failure can leave a partial stream or a new partial file.

## Model and checks

[KernelBytes.lean](../proof/KernelBytes.lean) models exact reads, widened storage
bounds, checked narrowing, nonempty round trips, ordered chunks and exclusive
creation. The file abstraction assumes stable regular inputs and an operating
system that implements exclusive creation. Callers choose trusted paths and
directories. The model leaves concurrent changes, filesystem semantics, device
failures, allocation, user computations, the compiler and the driver outside the
proof. The byte interface is independent of the bundled compiler stage.

Exercise both invocation paths with arbitrary bytes, multiple inputs, exact
length limits, invalid final words, empty results, an existing destination,
dependent scalar bounds and the original raw word format.
