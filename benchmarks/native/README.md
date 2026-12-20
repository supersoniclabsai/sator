# OPERA and LLVM on Linux x86-64

The [bootstrap and runtime comparison](bootstrap.md) measures the
SATOR runtime revision against the preceding self-hosted compiler on
Linux x86-64 and Apple Silicon. The earlier Linux runs below remain
available with their original compiler hashes.

Use the [self-hosted Linux compiler](../../opera/README.md#self-hosted-native-compiler)
with Rust, a C compiler, GNU nm and Python 3. Choose an available logical CPU
and a new output file. Run from the repository root.

```sh
python3 benchmarks/native/run.py ./opera --cpu 1 --out linux.json
```

The [runner](run.py) pins the process to one CPU. It links the same caller
to eight exported OPERA functions at each of four optimization levels and
to a [Rust reference](methods.rs) compiled by LLVM for generic x86-64.
There is no link-time optimization across this boundary. The inputs cover
a ripple adder, a linked four-bit calculation, an eight-bit contrast curve,
RGB332 luma, Morton interleaving, saturating addition, pixel addressing and
a bounded distance on a twelve-bit grid.

Each level must match the reference for 65,536 outputs for each of three
seeds and eight functions, or 6,291,456 word comparisons. The first 512
rows include all four-bit adder inputs. Two warm-ups precede 15 measured
rounds of four million calls per case. The order rotates and checksums must
match in every round. Ratios divide LLVM's median time by OPERA's median
at `-O3`. A ratio above one favors OPERA on that case.

The [initial Linux measurement](results-linux-x64-initial.json) predates
the new backends. Its SHA-256 is
`a72caf42f9837f8f8bb2da15aa130f795420badcf3967f8a8aebbad70b08c687`.
The runner, the two sets of functions and both example inputs match the
source hashes recorded in that file. Use the compiler hashes to
distinguish revisions. Do not extrapolate these scalar timings to the GPU.

## Reproduction with the self-hosted compiler

The [second Linux measurement](results-linux-x64.json) used the Linux
x86-64 compiler built at `-O1` from the source in `5dcaa2c`. The process
ran on logical CPU 1 of an AWS Intel Xeon Platinum 8259CL. Rust 1.100.0
used LLVM 23.1.5. The source hashes, driver, seeds and all output sums
match the initial run. The compiler reproduced its own executable three
times and reproduced the Wasm module used to build it.

Median times are in ns per call. The last two columns give function
sizes in bytes as reported by GNU nm.

| Function | O0 | O1 | O2 | O3 | LLVM | LLVM/O3 | O3 bytes | LLVM bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| ripple | 61.518 | 19.640 | 7.719 | 2.404 | 5.686 | 2.3649 | 18 | 142 |
| main | 16.109 | 2.950 | 2.943 | 2.400 | 2.357 | 0.9823 | 24 | 17 |
| curve | 136.180 | 33.498 | 2.631 | 2.631 | 2.824 | 1.0734 | 67 | 41 |
| luma | 376.380 | 37.539 | 3.515 | 3.403 | 3.032 | 0.8909 | 91 | 75 |
| morton | 27.389 | 5.534 | 4.323 | 4.277 | 4.187 | 0.9789 | 118 | 112 |
| saturate | 3.640 | 2.618 | 2.619 | 2.291 | 2.291 | 1.0000 | 9 | 11 |
| address | 4.122 | 2.431 | 2.293 | 2.295 | 2.295 | 1.0000 | 16 | 12 |
| distance | 7.579 | 2.946 | 2.705 | 2.944 | 2.618 | 0.8893 | 51 | 38 |

The geometric mean of the eight ratios was 1.086, compared with 1.099
in the initial measurement. OPERA was faster on `ripple` and `curve`.
The large gain on `ripple` raises the mean. The times for `saturate` and
`address` are indistinguishable at the precision shown. These results
describe one run on a shared machine. Repeating the experiment is
important when interpreting small differences.

The [separate object experiment](../objects/README.md) measures Apple
Silicon and Linux with a shared row buffer, different arithmetic workloads
and a Clang or Rust reference. Compare timings within each protocol.
