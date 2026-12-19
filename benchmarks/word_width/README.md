# One U64 or two U32s on a Tesla T4

Use **U64** as the default for modular arithmetic on a 64-bit value. In [SATOR-generated workers](workers.md), the U64 addition was faster than spelling out the carry with a comparison. Left shift and XOR took almost identical time. This separate CUDA C++ experiment found the same pattern, with one useful exception. A two-word addition that requested the hardware carry in inline PTX beat the ordinary CUDA C++ U64 addition. Both representations can express the correct computation. The actual instruction sequence matters.

## Arithmetic

The [benchmark](kernels.cu) updates 262,147 independent values. Both variants read the same packed 64-bit input and write the same packed 64-bit result. Addition and multiplication also read one packed operand per lane and reuse it in registers. Each step depends on the previous result. The launch uses 128 or 256 threads per block and the last block is partial.

The table reports **variant time divided by U64 time**. A ratio below one favors the pair. Each ratio is the median of 72 paired timings across three seeds and both block sizes. The last column shows the range of the six individual seed and block medians at 513 steps.

| Pair operation | 129 steps | 513 steps | Range at 513 |
| --- | ---: | ---: | ---: |
| Add with `sum < old_low` | 1.388 | 1.435 | 1.423–1.479 |
| Add with PTX `add.cc` and `addc` | 0.784 | 0.762 | 0.759–0.764 |
| Multiply low 64 bits | 1.260 | 1.242 | 1.196–1.244 |
| Shift left nine bits and XOR | 1.001 | 0.999 | 0.998–1.001 |

For 513 steps, the launch medians in microseconds were as follows. Each time is the median of 36 batches per configuration. The ratio of two independently aggregated times can differ from the median paired ratio.

| Operation | U64 at 128 | Pair at 128 | U64 at 256 | Pair at 256 |
| --- | ---: | ---: | ---: | ---: |
| Add with comparison | 158.594 | 234.662 | 179.378 | 256.896 |
| Add with PTX carry | 158.594 | 121.084 | 179.378 | 137.220 |
| Multiply | 200.076 | 239.132 | 250.216 | 311.210 |
| Shift and XOR | 176.814 | 176.896 | 205.784 | 205.332 |

The two carry instructions used 23.8% less time than CUDA C++ U64 addition at 513 steps. This result applies to this compiler and this loop. The SATOR workers generate their inputs in registers, use a different loop and store into two output planes. Compare variants **within** each harness. [Two additional runs](workers.md#control-with-explicit-ptx-carry) replaced the U64 addition in the SATOR worker itself with PTX carry instructions. In that loop U64 still won.

## Machine instructions

The executable's SASS disassembly gives these counts per loop, including control flow. Register counts are per thread.

| Operation | Loop instructions | Registers | Selected instructions |
| --- | ---: | ---: | --- |
| U64 add | 5 | 12 | `IADD3`, `IADD3.X` |
| Pair add with comparison | 9 | 10 | `IMAD.IADD`, `ISETP`, predicated `IADD3` |
| Pair add with PTX carry | 5 | 10 | `IADD3`, `IMAD.X` |
| U64 multiply | 8 | 12 | `IMAD`, `IMAD.WIDE.U32`, `IADD3` |
| Pair multiply | 9 | 12 | `IMAD`, `IMAD.WIDE.U32`, register moves |
| U64 shift and XOR | 7 | 10 | `IMAD.SHL.U32`, `SHF.L.U64.HI`, `LOP3.LUT` |
| Pair shift and XOR | 7 | 9 | `IMAD.SHL.U32`, `SHF.L.U32.HI`, `LOP3.LUT` |

The occupancy API allowed eight blocks per multiprocessor at 128 threads or four at 256 for every kernel. Both give the T4's theoretical maximum of 32 resident warps. All variants reported zero local and shared bytes. The instruction choices and data dependencies can still differ at equal occupancy. Actual occupancy was not sampled.

## Copy layout and alignment

Each launch reads and writes 4,194,304 eight-byte values, for 64 MiB of requested traffic. Each input alone is eight times the 4 MiB L2 cache. The table shows effective decimal GB/s from median time at 128 and 256 threads for the [513-step run](results.json). These copies have no arithmetic loop. A second run with 129 arithmetic steps repeated the copy comparison. The memory ratio for adjacent scalar words changed from 1.166 to 1.167 with aligned bases.

| Layout | Aligned 128 | Aligned 256 | +8 bytes 128 | +8 bytes 256 | Registers |
| --- | ---: | ---: | ---: | ---: | ---: |
| One U64 | 242.6 | 242.4 | 230.9 | 233.6 | 8 |
| One vector of two U32s, `uint2` | 242.6 | 242.7 | 230.9 | 233.6 | 8 |
| Two adjacent scalar U32s per lane | 209.3 | 206.2 | 210.2 | 207.7 | 12 |
| Two contiguous planes, low then high | 242.4 | 242.4 | 225.4 | 227.9 | 12 |

Aligned bases are multiples of 256 bytes. Adding eight bytes preserves natural alignment but changes where the warp crosses 32-byte sector boundaries. U64 and `uint2` compiled to identical 64-bit load and store instructions. The two remaining layouts used two 32-bit loads and two stores. Adjacent scalar words gave each of those instructions a stride of eight bytes across lanes. Separate planes gave a four-byte stride. The aligned planes performed like the vector load in this streaming workload. Actual traffic on the 256-bit memory bus can differ from the requested bytes because of caching and sector utilization.

## Reproduce

Use a quiet Linux system with Python 3.10 or newer, CUDA `nvcc`, `cuobjdump` and a compatible device. This run used an NVIDIA Tesla T4 and CUDA 13.5, compiler V13.5.37. Select the native `--arch` of the visible device, defaulting to `sm_75`. Run the following from the repository root with fresh output paths.

```sh
python3 benchmarks/word_width/run.py --out target/width-513.json
python3 benchmarks/word_width/run.py --steps 129 --out target/width-129.json
```

The [runner](run.py) requires a real backward branch in every arithmetic kernel. It rejects a missing image, wrong architecture, invalid timing, unbalanced order or failed validation. The [513-step report](results.json) and [129-step report](results-129.json) contain the input seeds, source hash, compiler flags, timing samples, trial positions, case summaries, machine loops and resource data. The positions array gives each listed variant's launch order for the corresponding trial.

The runner preheats the device with 256 multiplication launches. It checks each output against the CPU once before warmup, again after eight warmup launches and again after the timed batches. Each check compares every element and both boundary guards. Each arithmetic timing averages eight launches and each copy timing averages four. CUDA events bracket each batch on the same stream. This includes possible launch gaps and excludes allocation, transfers, initialization and correctness checks. Each seed uses 12 batches per arithmetic variant and 24 per copy layout. The order alternates for pairs and covers all permutations for groups of three and four variants.

The [protocol](../../research/gpu-word-width.md) requires a median difference of at least 5% and matching direction across all seed and block combinations for a consistent lead. All successful samples are retained. Clock rates were not fixed. For example, one U64 addition configuration ranged from 143.008 to 192.248 µs at 128 threads. Pairing measurements helps account for clock variations. It cannot remove every source of noise.

[GpuWordWidth.lean](../../proof/GpuWordWidth.lean) proves the updates, including carry and cross-products, over all 64-bit inputs and iteration counts. It also checks packing and natural alignment. The measured executables and hardware are validated separately. The language-level comparison and reproduction commands are in [workers.md](workers.md).
