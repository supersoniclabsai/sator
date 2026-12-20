# OPERA bootstrap and generated code

This comparison uses the previous self-hosted compiler at `2ccfa1d` and
the SATOR runtime and native emitters at `ba35b6d`. The [measurements](results-bootstrap.json)
include executable and source hashes, raw paired timings in nanoseconds,
the checked inputs, and the separate Apple object medians. Both builds
use `-O1` by default.

## Native bootstrap

Times are medians in milliseconds. The host was an Apple M5 on macOS or
one logical CPU of an Intel Xeon Platinum 8259CL on Linux. Each pair ran
on the same machine. Three warm-ups preceded 18 measured pairs, with each
compiler going first nine times in shuffled order. The clock includes
process startup, file I/O and exit. Checks and cleanup happen outside the
timed interval. All native compiler invocations used an empty `PATH`.

| Job | Mac before | Mac after | Linux before | Linux after |
|---|---:|---:|---:|---:|
| Assemble modules and build OPERA, O1 | 179.30 | 132.82 | 104.00 | 58.55 |
| Rebuild from own joined source, O1 | 49.33 | 15.20 | 76.35 | 39.14 |
| Rebuild from own joined source, O3 | 31.14 | 13.20 | 58.33 | 36.41 |
| Compile previous source to native, O3 | 31.33 | 12.51 | 58.61 | 34.06 |
| Compile previous source to Wasm | 17.07 | 9.32 | 43.53 | 24.92 |
| Check previous source | 14.98 | 7.52 | 38.54 | 21.44 |

The first job builds the SATOR assembler, runs `pack` and `join`, and
compiles the joined source once. It excludes the extra comparisons in
[the full rebuild](../../opera/README.md#self-hosted-native-compiler).
The next two jobs run one `bootstrap` per version with its own source and
matching optimization level. Each output must match the running executable.
The last three run both O3 compilers on the same 447,629-byte input. The
Wasm outputs were identical at 180,580 bytes.

## Size in bytes

| Artifact | O1 before | O1 after | O3 before | O3 after |
|---|---:|---:|---:|---:|
| OPERA Mach-O ARM64 | 594,624 | 363,456 | 528,576 | 346,944 |
| OPERA ELF x86-64 | 718,930 | 438,451 | 616,354 | 415,322 |
| OPERA PE x64 | 720,896 | 440,320 | 617,984 | 417,280 |
| Eight ARM64 function bodies | 1,136 | 504 | 228 | 228 |
| Eight x86-64 function bodies | 3,205 | 611 | 394 | 337 |

Full executables include their command-line runtime and format padding.
The object rows sum function bodies and exclude the caller. The new
compiler has 431 methods, up from 398. The joined input grew to 463,920
bytes, the Wasm seed from 11,599 to 11,813 bytes and the full compiler
Wasm from 180,580 to 200,229 bytes. At O0 the compiler executables grew
by 11.4% on macOS and 12.8% on Linux and Windows.

Linking the SATOR argument and output routines increases the size of
small standalone ELF programs. At O3, `rolling` grew from 749 to 1,664
bytes, `sweep` from 855 to 2,161 bytes and `total` from 759 to 1,706
bytes. All three Mach-O files remained 16,704 bytes after alignment.

## Application time

Each pair runs the same whole CPU program and checks its result on
every invocation. Times include process startup and output in milliseconds.

| Program | Mac before | Mac after | Linux before | Linux after |
|---|---:|---:|---:|---:|
| rolling O1 | 54.31 | 21.52 | 75.49 | 28.10 |
| rolling O3 | 38.79 | 20.61 | 37.60 | 25.50 |
| sweep O1 | 24.31 | 8.43 | 46.28 | 21.21 |
| sweep O3 | 10.53 | 8.16 | 20.67 | 15.15 |
| total O1 | 7.74 | 4.25 | 17.89 | 6.24 |
| total O3 | 4.63 | 3.68 | 7.65 | 6.48 |

For the function measurements, the following values are geometric means
of the eight per-function medians, in nanoseconds per call.

| Host and reference | O1 before | O1 after | O3 before | O3 after | LLVM |
|---|---:|---:|---:|---:|---:|
| Linux x86-64, Rust | 8.806 | 4.179 | 3.284 | 3.079 | 3.533 |
| macOS ARM64, Clang | 1.083 | 0.770 | 0.579 | 0.578 | 0.574 |

The [Linux caller](run.py) and the Rust reference were identical across
both builds. Each of four levels, three seeds and eight functions was
compared with 65,536 reference outputs per compiler, for 12,582,912
checked words. Paired measurements used one million calls per sample,
three warm-ups and 18 measured rounds. O3 included LLVM in each round.
The speedup against LLVM depends heavily on the ripple adder. The Apple
[object benchmark](../objects/README.md) used its own row-buffer caller
and Clang reference, four million calls and 15 rounds, in separate runs
for the two revisions. At O2 the Mac average increased from 0.760 to
0.777 ns per call. Small differences can vary across runs. Compare
implementations within each protocol and machine.

## Repeating the jobs

Use a fresh output directory per build and the same [loop sources](loops.sator)
and [recursive sum](../../examples/recursive_sum.sator) for both compilers.
Run from each checkout, substituting `macos-arm64` on Apple Silicon.
The native executable supplied to the first command must match that checkout.
The O3 executable built from O1 should reproduce itself when run again at O3.

```sh
bash tools/rebuild_native.sh ./previous/opera target/rebuilt -O1
export CPU_TARGET=linux-x64
PATH= target/rebuilt/opera bootstrap target/rebuilt/opera.sator --target "$CPU_TARGET" -O3 -o stage3
PATH= ./stage3 bootstrap target/rebuilt/opera.sator --target "$CPU_TARGET" -O3 -o again
cmp stage3 again
```

Run the following program jobs from the checkout that contains `loops.sator`.
Use a fresh output path for each executable and repeat with `-O1`.

```sh
PATH= ./stage3 build benchmarks/native/loops.sator --entry rolling --target "$CPU_TARGET" -O3 -o rolling
PATH= ./stage3 build benchmarks/native/loops.sator --entry sweep --target "$CPU_TARGET" -O3 -o sweep
PATH= ./stage3 build examples/recursive_sum.sator --entry total --target "$CPU_TARGET" -O3 -o total
PATH= ./rolling 6000000 7
PATH= ./sweep 262144 20
PATH= ./total 1 1048577 3
```

The respective outputs are `1638868867`, `312775298` and `1572864`.
Use the [native benchmark instructions](README.md) for standalone
function measurements. Their default round counts differ from the paired
experiment above.
