# SATOR PTX workers on the Tesla T4

Each [worker](workers.sator) updates the same 64 bits in a register loop. The comparison holds the number of lanes, launch shape, inputs, output layout and final stores fixed. Two U32 words encode the low and high halves of one 64-bit result. Every worker stores its results into two contiguous planes of U32 values. These measurements isolate arithmetic in the SATOR PTX path.

## Recorded run

Each entry gives median microseconds per worker launch. The ratio divides the pair time by the U64 time.

| Update | Iterations | U64 | Two U32 | Ratio |
| --- | ---: | ---: | ---: | ---: |
| Add a fixed word with carry | 17 | 5.590 | 7.578 | 1.355 |
| Add a fixed word with carry | 129 | 16.998 | 34.392 | 2.023 |
| Add a fixed word with carry | 513 | 61.755 | 139.330 | 2.256 |
| Shift left nine bits and XOR | 17 | 8.426 | 8.453 | 1.003 |
| Shift left nine bits and XOR | 129 | 34.469 | 34.498 | 1.001 |
| Shift left nine bits and XOR | 513 | 141.712 | 141.701 | 1.000 |

The U64 addition won at all three loop lengths. The shift and XOR medians were within 0.33% of each other. The timed additions used 12 registers per thread in each image. The shift tests used 10. All four images permitted eight resident blocks of 128 threads per multiprocessor according to the driver.

The assembled U64 addition used `IADD3` and `IADD3.X` to propagate carry. The explicit pair in the source computed the carry by comparison and selection, and the image contained `ISETP` and `SEL`. The shift cases both used a funnel shift and logical operations. This is a comparison of particular code generated for a Tesla T4. For other architectures and other ways of expressing carry, inspect the assembled loop and measure again.

## Reproduction

Use a Linux system with an SM 7.5 device, CUDA driver, `ptxas` on the search path and Python 3.10 or newer. This run used an NVIDIA Tesla T4, driver 620.70.10 and CUDA 13.5. The [raw report](workers.json) has the SHA-256 of each device image, every recorded time and the hashes of all validated outputs.

```sh
cargo build --locked --release --bin opera
python3 benchmarks/word_width/workers.py --opera target/release/opera --out target/worker-times.json
```

The [runner](workers.py) invokes OPERA's cubin emitter for each selected entry and launches the emitted `st_worker_N` function directly via the CUDA driver. Each batch contains ten launches of 262,147 lanes. For each of three seeds, three warmup launches precede twelve timed pairs, alternating which variant runs first. CUDA events bracket the batch in one stream. The report uses the median of 36 batch averages per variant. The timings include launch gaps, work and result stores. They exclude compilation, context creation, host transfers and the reduction that the full entry point would perform after the worker.

After each seed and loop length, the runner compares both full output buffers and checks seven positions against an independent integer implementation. [GpuWordWidth.lean](../../proof/GpuWordWidth.lean) proves both mathematical recurrences by induction for every initial word and iteration count. Execution on this device and the translation to instructions are tested separately.

## Control with explicit PTX carry

To isolate instruction selection, `--carry` compiles only `bench0` and replaces its single packed register addition with adjacent `add.cc.u32` and `addc.u32` instructions. Both versions retain the same input generation, loop, stores, assembler options and launch code. The script checks the expected packing pattern and aborts if that pattern changes. The [carry theorem](../../proof/GpuWordWidth.lean) relates the flag to overflow of the low word. `addCC_chain` proves correctness for any number of iterations.

```sh
python3 benchmarks/word_width/workers.py --opera target/release/opera --carry --out target/carry.json
```

The U64 image has the same digest as the original worker. Both control runs produced the same output digests as the other two addition variants for each seed and iteration count. Each variant again used 12 registers and permitted eight blocks per multiprocessor.

| Iterations | U64 (µs) | Pair with PTX carry (µs) | Pair / U64 | Repeat ratio |
| ---: | ---: | ---: | ---: | ---: |
| 17 | 5.648 | 6.098 | 1.080 | 1.071 |
| 129 | 17.082 | 20.979 | 1.228 | 1.227 |
| 513 | 57.509 | 73.357 | 1.276 | 1.273 |

See the [first run](carry.json) and [independent repeat](carry-repeat.json). The explicit carry recovered most of the cost of a hand-coded comparison. U64 remained faster in this SATOR loop at every measured length. The [CUDA C++ benchmark](README.md) found a different ranking with another loop and memory layout. The results support keeping U64 as the default on this path.
