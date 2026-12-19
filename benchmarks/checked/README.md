# Checked row sweeps

Measure the same checked procedure with adjacent sweeps fused or separate, and a worker limit of one or four. This runner uses Linux, Python 3.10 or newer, Lean 4.36.0, stable `rustc` and the SATOR compiler. Set `SATOR_LEAN` to the absolute path of Lean when it is outside `PATH`. No Python packages are required.

From the repository root, pick four allowed logical CPUs, one per physical core. The runner checks the affinity mask and Linux package/core IDs. Use a fresh JSON path on every run.

```sh
cargo build --locked
lscpu -e=CPU,SOCKET,CORE
taskset -pc $$
python3 benchmarks/checked/run.py --sator target/debug/sator --cpus 0,1,2,3 --out target/checked-cpu.json
```

The default is 262,143 rows. Use `--rows 4097` for a smaller check. The common range of 2 through 262,143 keeps the two pointers distinct and the four-column shift within the cell limit.

| Case | Work per row | Expected sweep groups with fusion |
| --- | --- | --- |
| [shift](../../examples/shift.sator) | Read an immutable U64 and exchange two nested fields. Add a scalar, preserving a U32 flag. | One group of two |
| [light](light.sator) | XOR one U32 with a scalar. A single pass controls for cases without a fusion opportunity. | One group of one |
| [mixed](mixed.sator) | Update both U64 and U32 with wrapping arithmetic and XOR. A point update from the last row to the first separates two groups. | Two groups of three |

## Timing boundaries

`sator rust` checks each schedule in Lean. `--no-opt` keeps the sweeps separate at this step. Both emitted sources then go through the same `rustc -O -Ccodegen-units=1 --edition=2021 -Dwarnings` command. Compilation and proof checking finish before measurement.

* `process` uses the unmodified executable. Python times the whole `--raw` invocation, including process startup, pipes, parsing, allocation, execution and serialization.
* `apply` uses a separate copy of the generated source. The harness renames the original `main` and calls it from a new entry. It places a Rust `Instant` timer around the single `apply` call, including thread creation, computation and joins. Parsing and worker configuration finish before the timer. The program consumes and serializes the final memory after the timer. Each sample is a new process with freshly prepared input.

Every invocation, including warmups and diagnostic runs, must return the entire expected binary result from a separate serial Python calculation. An untimed `ROTAS_CHECKED_STATS=1` invocation per configuration records the actual worker count, row cost and number of sweeps per group. Timed runs disable statistics. A limit of four can produce fewer workers. In particular the short second sweep of `shift` may use fewer workers than the combined sweep. See the [dispatch policy](../../research/indexed-dispatch.md).

The runner pins the one-worker variants to the first core and the four-worker variants to all four. For each case and timing boundary it keeps two warmup rounds and twelve measured rounds, rotating four configurations and three input seeds. Every configuration occupies every position once for each measured seed. The JSON retains all elapsed times in nanoseconds, medians, minima, maxima, order, seeds, group diagnostics, compiler versions, host topology and SHA-256 digests. Temporary binaries are removed after each case.

Use matched worker limits and timing boundaries to compare the two schedules. At four slots, fusion can also change the selected team size. Process latency can be dominated by transfers. Inspect the individual samples and host contention before interpreting small differences.
