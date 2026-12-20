# Scalar object benchmark

This experiment compares exported functions using the same ABI and the
same separately compiled [C caller](caller.c). The LLVM reference is a
handwritten implementation in [C](methods.c) or [Rust](methods.rs).
OPERA compiles the [ripple adder](../../examples/adder/ripple.sator),
the [linked example](../../examples/linked/main.sator) and six
[arithmetic functions](methods.sator). The references may express the
calculation more directly. For example, the reference for `ripple` adds
the two masked digits and carry. This compares the final functions.
Their intermediate representations can differ.

## Run

Use a self-hosted executable from the [native build](../../opera/README.md#self-hosted-native-compiler).
The runner needs Python 3, a C compiler, `objdump` and the chosen LLVM
frontend. Start at the repository root with a fresh output filename.

```sh
python3 benchmarks/objects/run.py target/opera-local/opera --reference clang --out apple.json
python3 benchmarks/objects/run.py ./opera-linux-x64 --reference rustc --cpu 1 --out linux.json
```

On Linux use a CPU in the allowed affinity set. The default reference
is `rustc` with optimization level 3, abort on panic and the target CPU
`x86-64` on Linux or `apple-m1` on Darwin. The Clang alternative uses
`-O3` with `-march=x86-64` or `-mcpu=apple-m1`. Objects are linked
individually to the same caller without link-time optimization.

Before timing, the runner compares every output byte at `-O0` through
`-O3` against the reference for 65,536 rows per seed and three seeds.
There are 6,291,456 comparisons across eight functions. The timer covers
a loop of four million calls over 1,024 repeating rows with a running
checksum. Input generation, startup, compilation and linking are outside
the interval. Two warm-ups precede 15 measured rounds. The order rotates
each round and all five checksums must agree.

## Apple Silicon results

The [raw run](results-macos-arm64.json) records Apple Clang 21.0.0,
macOS 26.6, hashes of the compiler and input files, per-object sizes,
checksums, every timing and the execution order. The host did not expose
the chip model or CPU affinity. The `apple-m1` setting names the compiler
target. Timings are median nanoseconds per call including the caller loop.
The last column reports instruction bytes for Clang and OPERA `-O3`.

| Function | Clang | O0 | O1 | O2 | O3 | Clang / O3 bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| ripple | 0.495 | 30.716 | 4.044 | 2.072 | 0.496 | 24 / 24 |
| linked | 0.486 | 7.925 | 0.930 | 0.813 | 0.485 | 24 / 24 |
| curve | 0.482 | 1.661 | 0.480 | 0.480 | 0.482 | 12 / 12 |
| luma | 0.760 | 36.316 | 3.728 | 0.760 | 0.764 | 48 / 48 |
| morton | 1.288 | 14.488 | 1.732 | 1.492 | 1.246 | 76 / 72 |
| saturate | 0.465 | 1.304 | 0.599 | 0.600 | 0.463 | 12 / 12 |
| address | 0.464 | 1.802 | 0.492 | 0.465 | 0.467 | 16 / 16 |
| distance | 0.512 | 2.006 | 0.512 | 0.509 | 0.511 | 20 / 20 |

The geometric mean of Clang time divided by OPERA `-O3` time was
1.004. Treat this as a tie. Seven functions had identical code sizes
and `morton` used one fewer ARM64 instruction with OPERA. Small timing
differences can reflect scheduling and frequency changes. These results
are specific to the eight functions and this run. They do not establish
performance on x86-64, on the GPU or for whole programs.

## Linux results

The [Linux run](results-linux-x64.json) used a Xeon Platinum 8259CL,
logical CPU 1 and Rust 1.100.0 with LLVM 23.1.5. The geometric mean was
0.980 for LLVM time divided by OPERA `-O3` time. This is the same
row-buffer experiment as the Mac run with a different reference language.
See the [original Linux harness](../native/README.md) for the separate
comparison with the earlier OPERA revision.

Both JSON files predate the move of this supplemental suite from
`benchmarks/native` to `benchmarks/objects`. To check source hashes use
the new directory for the benchmark files. The contents are unchanged.
