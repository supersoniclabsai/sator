# Tiling an immutable intermediate

A program can use a first parallel map to generate a long vector of words and a second map to consume equal, independent, consecutive blocks of that vector. For 16,777,216 words, one generation writes 64 MiB and consumption reads another 64 MiB. At 128 rounds this amounts to 16 GiB of logical write and read traffic. A width of 8,192 words gives a 32 KiB block. Processing one block at a time can improve locality and bound intermediate storage. These counts measure accesses specified by the program. Hardware cache behavior determines the actual memory traffic.

## Schedule

[Halide's discussion of schedules](https://github.com/halide/Halide/blob/main/tutorial/lesson_08_scheduling_2.cpp) describes the tradeoff among global intermediates, local storage and repeated computation. [Stream fusion](https://doi.org/10.1145/1291151.1291199) studies elimination of intermediate collections. Here every source element still runs exactly once on success. A worker generates a contiguous subvector, then passes that complete private subvector to the original consumer. Keeping two loops per block allows vectorized generation even if consumption involves a dependent update. An index-dependent consumer needs additional justification.

The [CPU emitter](../src/kernel/rust/tiles.rs) checks the following restrictions.

* Two adjacent statements declare a U32 word map and then a map or integer sum reading it. The second result can also be returned directly. The first binding occurs exactly once as a shared array capture. No read, write, borrow, reassignment, length inspection or swap can refer to it later, even in nested blocks.
* The generator is a short total computation over immutable copied scalars, using the same conservative [analysis](threading.md) that limits thread creation. The generator count and captures must be evaluated once in source order. The consumer count and other arguments must be scalar literals or scalar bindings. Reading them before the independent generation cannot introduce an effect or a fault.
* The consumer receives a block number, the immutable word vector and a scalar width. It computes the start as block number times width. Its only access is through the counter of a loop from start up to start plus width. The block number, start and counter have no other uses. The width is unchanged. Each consumer can then be passed block number zero and a private slice. Its loop still visits exactly the corresponding words, and arithmetic, other checked indexing, local mutation and output order stay intact.
* Check the product of block count and width for overflow and equality with the producer count. Require at least 16,384 words overall and widths from 256 to 65,536 words. These thresholds are heuristics. A rejected shape or guard retains the original whole-vector semantics. A reusable loop slot releases its previous reservation on the tiled path. Its usual end-of-iteration save sees an empty vector, which incurs no charge.

On the tiled path one worker holds at most 256 KiB of temporary word payload for this dispatch at once. The 256-worker cap gives 64 MiB total before allocator metadata, worker stacks, consumer results and nested invocations. The normal full vector remains necessary when any other observer can use it. Private buffers use Rust [owned vectors](https://doc.rust-lang.org/std/vec/struct.Vec.html) and checked slice indexing. A [scoped thread](https://doc.rust-lang.org/std/thread/fn.scope.html) cannot publish a partial map on failure. Out-of-memory handling and the reporting order of simultaneous failures remain outside the equivalence model.

## Typed sums

The input stream and the reduction have independent widths. A U32 stream can feed consumers returning U32, I32, U64, I64 or Nat. Resolve the reducer from the checked result of the second dispatch before emitting either branch of the shape guard. Both branches must apply the same conversion to each block result and the same interpretation to the joined value. Return and local-binding forms follow the same rule. Keep the ordinary map path for a consumer that produces an array of results. An unsupported sum must leave the original dispatches intact.

Use modular addition at 32 or 64 bits for machine words. For signed results, transfer each block value to its [unsigned representation](numeric-types.md) of the same width, then read the final bits as signed after joining the partial sums. Nat requires exact natural addition including intermediate values above 64 bits. Its owned values can move directly into the natural reducer. This leaves the U32 producer, the block indices and the private stream payload bound unchanged. Total memory also includes the consumer state and possibly large natural partial sums.

[KernelTileSum.lean](../proof/KernelTileSum.lean) composes the guarded observation theorem with the [word](../proof/SignedWords.lean) and [natural](../proof/NaturalInduction.lean) combination laws. It relates arbitrary contiguous groups of block results to the eager left fold, including empty partitions, the signed interpretation and the fallback when sizes disagree. The model assumes a checked consumer and successful evaluation. Failed block observations still use the original checked error theorem.

## Validation

[Tiles.lean](../proof/Tiles.lean) uses the row-major partition theorem from [Threading.lean](../proof/Threading.lean) to prove coverage of every source index exactly once. It also proves the local-to-global index relation without unsigned wrap, equality of the observed input sequences and preservation of a consumer result, including a checked failure. It covers ordered map outputs, wrapping sums, capture evaluation and the guard. The model assumes a total producer, observational dependence only on the private sequence and correct classification by the compiler. The proof leaves Rust compilation and hardware execution outside its scope.

[Tests](../src/kernel/rust/tiles/tests.rs) compare emitted code against a separate serial checksum. They alternate compatible and incompatible dimensions in the same loop, checking side effects of count and capture expressions as well as reuse of a former whole-buffer slot. Extra array uses, mutable coordinates, inspected lengths, partial reads and potentially failing generators disable the optimization. An overflowing product cannot pass the runtime guard. Both mismatched lengths and a checked consumer failure suppress the final output.

## Measurements

The initial comparison compiled three schedules for a two-pass histogram. Each of 128 rounds generates 16,777,216 keys, counts them in 2,048 independent blocks of width 8,192, combines each of 256 columns in order and folds the totals into a checksum. At four workers on Linux x86-64, three rotating-order samples gave medians of 1.985 seconds for the complete vector, 0.760 seconds for private blocks and 0.922 seconds for directly computing each scalar at the point of use. A private block keeps the generator's loop independent of the update to the appropriate bin. Direct scalar generation was slightly faster on simpler reductions in the pilot. The block transformation can call the original checked consumer unchanged.

For the integrated compiler, compare identical input programs using the [same scheduler](threading.md) with and without the new transformation. Use an Intel Xeon Platinum 8488C, rustc 1.100.0 with `-O -Ccodegen-units=1`, default instruction set and one worker on CPU 0 or four workers on CPUs 0 through 3. Execute a warmup of each version, then five alternating pairs. Measure elapsed time including process launch and collect peak resident memory with GNU time. Exclude compilation. All 168 processes printed the expected checksum. The histogram expected 122845198. The two other programs use six rounds of 4,194,304 generated words and either a rolling per-block checksum followed by a serial fold, or a wrapping sum.

| Consumer | Width | Whole 1, ms | Tiled 1, ms | Whole 4, ms | Tiled 4, ms | Whole 4, KiB | Tiled 4, KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Histogram | 8,192 | 3,318.65 | 2,439.79 | 2,004.44 | 766.20 | 70,028 | 4,304 |
| Checksum | 256 | 49.91 | 41.04 | 31.52 | 12.84 | 18,400 | 2,124 |
| Checksum | 4,096 | 55.16 | 42.43 | 32.05 | 13.09 | 18,368 | 2,140 |
| Checksum | 32,768 | 57.16 | 43.39 | 34.03 | 13.00 | 18,368 | 2,508 |
| Sum | 256 | 26.52 | 12.00 | 25.96 | 5.50 | 18,496 | 1,996 |
| Sum | 4,096 | 26.11 | 11.66 | 27.27 | 6.07 | 18,372 | 1,996 |
| Sum | 32,768 | 26.17 | 12.11 | 27.19 | 6.23 | 18,520 | 2,396 |

All values are medians. The four-worker histogram ranged from 1.738 to 2.088 seconds for the full vector and 0.762 to 0.848 seconds for the private blocks. One-worker median peak memory fell from 69,616 to 4,008 KiB. The shorter controls are especially sensitive to launch and scheduling costs. The machine was shared, and other input sizes and processors can favor different schedules.
