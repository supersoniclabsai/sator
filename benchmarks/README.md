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

The archived measurements predate this checkout. The language, command, filename and environment labels in the archive have been normalized to the current names. The hashes refer to the original artifacts. No timing or checksum was recomputed.

[Recorded measurements and build settings](results.json) cover 168 small checks, 48 warmup processes and 288 timed processes on a Linux x86-64 virtual machine with an Intel Xeon Platinum 8488C. CPU 8 ran the one-worker tests. CPUs 8 through 11 ran the four-worker tests. The toolchains were SATOR 0.1.0, GCC 13.3.0, Rust 1.100.0 and Go 1.27.5. Each cell shows median wall time in milliseconds, followed by the minimum and maximum in parentheses.

| Workload | Workers | SATOR | C | Rust | Go |
| --- | ---: | ---: | ---: | ---: | ---: |
| dot | 1 | 97.43 (97.19–97.77) | 216.65 (215.75–217.18) | 120.37 (120.26–121.06) | 327.82 (326.12–328.41) |
| dot | 4 | 22.94 (22.80–23.31) | 55.11 (54.71–55.43) | 30.97 (30.74–31.16) | 80.69 (73.83–87.81) |
| nearest | 1 | 223.26 (222.60–223.77) | 324.49 (323.72–325.14) | 297.58 (296.73–297.83) | 510.22 (509.35–511.20) |
| nearest | 4 | 48.94 (48.59–49.11) | 80.84 (80.41–82.47) | 75.55 (71.86–75.75) | 128.87 (116.12–158.90) |
| spring | 1 | 967.09 (964.13–1001.36) | 969.58 (965.01–999.86) | 963.96 (960.82–996.11) | 965.42 (961.65–1003.28) |
| spring | 4 | 246.98 (245.78–314.10) | 245.19 (244.32–370.11) | 244.42 (243.36–318.72) | 246.27 (244.36–390.02) |

SATOR had the lowest median on the dot product and nearest-point workloads at both worker counts. All four spring medians were within 1.1% at each worker count. The results describe this machine and these implementations.
