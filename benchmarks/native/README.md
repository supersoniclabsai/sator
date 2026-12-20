# OPERA and LLVM on Linux x86-64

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

The [separate object experiment](../objects/README.md) measures Apple
Silicon and Linux with a shared row buffer, different arithmetic workloads
and a Clang or Rust reference. Compare timings within each protocol.
