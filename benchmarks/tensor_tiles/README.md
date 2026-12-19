# Ordered dense CPU products

[The layer](layer.sator) computes `relu(add(matmul(x, w), bias))`. Each input row has `K` elements, each weight row has `N` elements, and the `M` output rows share a bias vector. [The Rust control](layer.rs) specializes the width and keeps a full row of accumulators. Both SATOR programs and the control use the same input and output driver. SATOR also executes the checked plan, which can describe more than one operation. The native worker limit and the control both include the calling thread.

## Results

The [recorded run](results.json) used Linux x86-64, an Intel Xeon Platinum 8488C, rustc 1.100.0 with LLVM 23.1.5 and Python 3.12.3. One worker ran on logical CPU 0. Four workers could use logical CPUs 0–3, each on a separate physical core. The table gives median **execution time in milliseconds**. Each cell shows one worker followed by four.

| Type | M × K × N | Previous 4 × 32 | Current 4 × 64 | Rust row |
| --- | --- | ---: | ---: | ---: |
| F32 | 256 × 256 × 256 | 2.818 / 1.033 | 1.173 / 0.571 | 1.702 / 0.719 |
| F32 | 131 × 193 × 173 | 0.884 / 0.428 | 0.371 / 0.269 | 0.444 / 0.273 |
| F32 | 255 × 257 × 259 | 3.113 / 1.807 | 1.360 / 0.942 | 2.036 / 1.229 |
| F64 | 256 × 256 × 256 | 4.677 / 2.569 | 2.655 / 1.601 | 3.479 / 2.134 |
| F64 | 131 × 193 × 173 | 1.220 / 0.778 | 0.696 / 0.510 | 1.000 / 0.628 |

On the square F32 layer the current execution time was lower in all 18 rounds against each control at both thread counts. Whole-process medians for the same layer were 5.507 / 2.735 ms before, 4.440 / 2.394 ms after, and 4.873 / 2.605 ms for the Rust row. The improvement in computation accounts for only part of the work when using pipes.

A separate run added `-Ctarget-cpu=native` to all three programs for the square F32 execution test. Medians were 2.089 / 0.735 ms before, 0.906 / 0.435 ms after, and 0.936 / 0.439 ms for the Rust row. The revised code beat the Rust control in only ten of the eighteen four-worker rounds. Small differences such as this one and the 131 × 193 × 173 F32 four-worker result are inconclusive. The compiler, dimensions, host contention and CPU features can all change the ordering.

## Reproduce

The measured compiler revisions were `3ac5d25b740684bbd7762f1abeff50251a7b9cb4` and `24fd76405bbb0e0a5b9159de4024fa0a9b33fa87`. Their only source difference was the [CPU executor](../../src/tensor/standalone/runtime.rs). From a checkout containing these commits, run the following on Linux. Pick four allowed CPUs on distinct physical cores.

```sh
work=$(mktemp -d)
git archive --prefix=previous/ 3ac5d25b740684bbd7762f1abeff50251a7b9cb4 | tar -x -C "$work"
git archive --prefix=current/ 24fd76405bbb0e0a5b9159de4024fa0a9b33fa87 | tar -x -C "$work"
for version in previous current
do
  cargo build --locked --release --bin sator --manifest-path "$work/$version/Cargo.toml" \
    --target-dir "$work/$version/target"
done
python3 -B benchmarks/tensor_tiles/run.py --cpus 0,1,2,3 \
  --previous "$work/previous/target/release/sator" \
  --current "$work/current/target/release/sator" --out "$work/measurements.json"
```

[The runner](run.py) obtains Rust from each compiler and builds all programs with `--edition=2021 -Dwarnings -Cstrip=symbols -Ccodegen-units=1 -O`. It substitutes the dimensions and scalar type in the Rust control for each additional case. Each invocation is a fresh process with `--raw` input and `ROTAS_THREADS` set to the worker limit.

* **Execute** times the computation inside the process. The timer includes worker creation and joins. Argument parsing, matrix allocation and serialization happen outside the timer.
* **Process** times the uninstrumented executable from the parent, including startup, pipes, allocation, computation, output and exit.
* **Native** repeats the execution test with host CPU features enabled.

Each combination has three warmup rounds and 18 measured rounds. The seeds 7, 123456789 and 4294967295 each visit all six program orders. No measured samples are discarded. Entries of `x` and `w` are integers from −8 to 8, and bias entries range from −32 to 32. All intermediate integers fit exactly in F32 and F64. Python computes the result independently with integer arithmetic and checks every byte on all 1,386 invocations, including warmup. [The regression tests](../../tests/tensor_native.rs) cover rounding, exceptional values and reused storage separately.
