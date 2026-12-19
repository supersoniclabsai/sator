# Native CPU benchmarks

Measure three regular numerical loops on the same machine. Each program reads its parameters at run time and prints one unsigned decimal checksum with a final newline. The measured unit is one process, including startup, scheduling, computing and printing the answer. Building the programs, checking the answer and running the independent Python calculation happen outside the timer.

## Workloads

Each group owns 64 consecutive rows. The row input is its index modulo 65,536. Each run visits the same input space repeatedly to give the timers enough work. The default 32,768 groups visit 2,097,152 rows, or 32 passes, with 128 steps per row. All four implementations run the full loops. Inputs are generated arithmetically. No model weights or benchmark data need downloading.

| Case | Work at each row | Value accumulated |
| --- | --- | --- |
| `dot` | Compute a dot product of two generated vectors with unsigned eight-bit entries held in 32-bit words | Sum of the products |
| `nearest` | Search generated 2D points on a 4,096 by 4,096 grid | Minimum squared Euclidean distance |
| `spring` | Advance a damped spring in binary32, updating velocity before position | Bits of the final position |

All integer calculations wrap at 32 bits. Squaring an unsigned wrapped difference gives the correct square modulo 2³². The largest sum of two squared differences is 33,538,050, so the minimum uses the exact distances. With no candidates the row contributes the maximum word before weighting. Each result is multiplied by twice the row input plus one before adding. This makes the output sensitive to reordering the values assigned to rows. A single checksum can still miss an error.

The spring starts from a generated position and velocity. At each step subtract 1/64 of the position from the velocity, multiply the velocity by 255/256, then add it to the position. Round at each operation. Use baseline x86-64, disable C floating-point contraction and use explicit binary32 conversions in Go.

[Kernel.lean](../proof/Kernel.lean) proves that splitting a wrapping sum into disjoint ordered chunks preserves the result. [Dispatch.lean](../proof/Dispatch.lean) checks grouping independent rows while keeping each row's state transitions in order. [Benchmark.lean](../proof/Benchmark.lean) specifies why the reference calculation can use one period and a remainder. These are properties of the calculation. The measured times and the four compiled programs require their own checks.

## Measurement protocol

Use one worker pinned to the first logical CPU and four workers on four separate physical cores. All programs receive the same CPU set. SATOR uses `par_sum` and lowers these loop kernels to Rust compiled by `rustc`. The Rust entry is handwritten, C uses OpenMP and Go uses goroutines. Each implementation chooses its own work distribution. This measures the ordinary native execution paths for these workloads. The comparison does not measure the scalar x86 emitter, recursive interaction-net reduction, GPU execution or compilation.

Run two warmup rounds, then twelve measured rounds. Rotate the inputs 7, 123456789 and 4294967295. Each language sees every position in the running order once per measured seed. Use all measured times, including slow runs. Report the median with the range, and keep every raw sample. The host may experience contention and changes of clock frequency. Small differences can change sign between runs. Avoid inferring a universal ranking from these kernels.

## Reproduce

Use Linux x86-64 with at least four cores available to the process. Install stable Rust and Cargo, GCC with OpenMP, Go 1.21 or newer and Python 3.10 or newer. The [runner](run.py) uses the Python standard library. From the repository root, choose one logical CPU from each of four distinct physical cores. Check both the socket and core columns on multisocket systems.

```sh
cargo build --release --locked
lscpu -e=CPU,SOCKET,CORE
taskset -pc $$
python3 benchmarks/run.py --cpus 8,9,10,11 --out target/results.json
```

Replace the four CPU IDs with your selection. The runner checks the affinity mask, checks the core topology when available, and refuses to overwrite a report. For a quick check, add `--groups 1025 --steps 11`. To keep the executables, set `--work target/bench-bin` on the first run and add `--reuse` with a fresh report name on the next run. Reuse requires the recorded tool versions, file digests and compiler binary to match.

The [SATOR](kernels.sator), [C](kernels.c), [Rust](kernels.rs) and [Go](kernels.go) implementations share one [Python reference](oracle.py). Python computes distances with signed differences and unbounded integer arithmetic and rounds spring operations through a binary32 representation. The runner checks each program on seven small inputs per workload and worker count before timing. These include empty work, maximum seed, partial partitions and a zero-step search. A mismatched output, extra stderr, unexpected exit or timeout stops the run.

## Recorded run

[Recorded measurements and build settings](results.json) cover 168 small checks, 48 warmup processes and 288 timed processes on a Linux x86-64 virtual machine with an Intel Xeon Platinum 8488C. CPU 8 ran the one-worker tests. CPUs 8 through 11 ran the four-worker tests. The toolchains were SATOR 0.1.0, GCC 13.3.0, Rust 1.100.0 and Go 1.27.5. Each cell shows median wall time in milliseconds, followed by the minimum and maximum in parentheses.

| Workload | Workers | SATOR | C | Rust | Go |
| --- | ---: | ---: | ---: | ---: | ---: |
| dot | 1 | 84.73 (84.44–85.46) | 187.29 (186.83–188.23) | 107.45 (106.97–107.89) | 257.60 (257.02–258.69) |
| dot | 4 | 22.10 (21.84–22.52) | 47.96 (47.43–48.24) | 27.94 (27.68–28.38) | 67.10 (66.14–71.18) |
| nearest | 1 | 186.42 (185.88–187.61) | 272.68 (271.75–273.91) | 234.60 (232.93–235.52) | 418.36 (417.00–420.96) |
| nearest | 4 | 46.94 (46.58–71.54) | 69.71 (69.36–70.22) | 60.01 (59.78–60.26) | 108.47 (107.24–110.71) |
| spring | 1 | 255.53 (254.73–256.88) | 979.53 (977.72–985.20) | 974.45 (972.31–977.02) | 977.48 (975.51–983.08) |
| spring | 4 | 65.11 (64.92–65.38) | 247.90 (247.06–248.97) | 246.73 (246.28–247.33) | 247.91 (247.15–250.40) |

SATOR had the lowest median in these six measurements. The spring loop advances four independent rows at a time. On this host it took 255.53 ms with one worker and 65.11 ms with four. Different vectorization strategies, processors or scheduling can change the ranking. The data covers these three workloads on this machine.
