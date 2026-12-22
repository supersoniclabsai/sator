<h1 align="center"><img src="media/sator.png" width="100%" alt="SATOR by Supersonic Labs"></h1>

SATOR is an experimental language for software and digital circuits. A pure function can produce a native executable, a WebAssembly module and combinational Verilog. You can specify a law separately and ask TENET to check it with Lean.

SATOR originated at Supersonic Labs, where Júlia Klee conceived the language and conducted the initial research.

[Quick start](#quick-start) · [Tests and packages](#tests-and-packages) · [CPU benchmarks](#cpu-benchmarks) · [GPU benchmarks](#gpu-benchmarks) · [Interaction nets](#interaction-nets) · [Parallel recursion](#parallel-recursion) · [Bit masks](#bit-masks-and-comparisons) · [Proofs and circuits](#proofs-and-circuits) · [CPU and GPU kernels](#parallel-kernels) · [Dependent types](#dependent-types) · [Tensors](#tensors) · [Services and libraries](#services-and-libraries) · [Research](research/README.md)

## Quick start

For prebuilt tools, choose a [release archive](https://github.com/supersoniclabsai/sator/releases) for Linux x86-64, Windows x64 or macOS on Intel or Apple Silicon. The [release guide](RELEASE.md) covers installation, checksums and the portable Wasm compiler.

To build from source, install Git and a recent stable [Rust toolchain](https://rustup.rs/). Put Cargo's bin directory on your `PATH`. The first build works without Lean or a GPU.

```sh
git clone https://github.com/supersoniclabsai/sator.git
cd sator
cargo install --path . --locked
opera check
sator test
sator run
opera build
```

`sator run` evaluates the net and prints **42**. To run the native executable, use `./build/soma` on Linux or macOS, or `.\build\soma.exe` on Windows. Both print **42**. The build also produces a native object, `soma.wasm` and `soma.v`.

| Component | Role | Try it |
| --- | --- | --- |
| [SATOR](examples/soma.sator) | Language and command line | `sator run` |
| [TENET](src/tenet.rs) | Proof checker backed by Lean | `tenet prove examples/adder` |
| [OPERA](src/cli/opera.rs) | Compiler | `opera build` |
| [ROTAS](src/kernel/rotas.rs) | Parallel kernel runtime | `ROTAS_THREADS=4 sator run examples/recursive_sum.sator` |
| [AREPO](src/cli/arepo.rs) | Package manager | `arepo list` |

A [standalone subset of OPERA](opera/README.md) can compile its own SATOR source to WebAssembly. Run `python3 tools/seed.py opera/compiler.sator -o compiler.wasm` with Lean 4.36.0 to build and check the first generation without Rust. Check that the compiler reproduces itself in Lean with `tenet verify opera/compiler.sator --self-host --wasm compiler.wasm`. Subsequent generations need only Node and the SATOR source. The [single-module compiler](opera/README.md#one-compiler-module-for-three-wasm-targets) can also emit linked scalar and binary64 Wasm without loading separate compiler stages. Python and Lean alone can [build and replay mutable kernels](opera/README.md#replay-a-mutable-kernel) and build [scalar and binary64 Wasm applications](opera/README.md#compiling-applications-directly-from-source) and Linux x86-64 executables for [scalar](opera/README.md#linux-x86-64-executables) and [binary64](opera/README.md#binary64-linux-x86-64) programs.

Create a package with `sator new demo`, run its unit tests with `sator test demo` and install its command with `sator install --path demo`. [AREPO](#tests-and-packages) handles these commands through either `sator` or `arepo`.

On Apple Silicon, the [self-hosted compiler](opera/README.md#self-hosted-native-compiler) writes ARM64 Mach-O programs and objects directly. It can also generate Swift source. The Cargo host keeps the system toolchain for Intel Macs and for programs outside the autonomous dialect. For a verified scalar executable choose `--target linux-x64` or `--target windows-x64`. The native proof does not cover macOS.

### Rebuild OPERA on Apple Silicon

Start with a trusted seed. The example uses the Cargo command to produce it. Lean can also [build the seed from source](opera/README.md#standalone-compiler). Swift and JavaScriptCore host the first Wasm programs. SATOR assembles the compiler modules and produces the native executable.

```sh
opera bootstrap -o seed.wasm
bash tools/build_apple.sh seed.wasm target/opera-local
target/opera-local/opera run examples/soma.sator
target/opera-local/opera build examples/soma.sator --target macos-arm64 -o soma-arm64
./soma-arm64
bash tools/rebuild_native.sh target/opera-local/opera target/rebuilt
cmp target/opera-local/SHA256SUMS target/rebuilt/SHA256SUMS
```

Both example runs print `42`. The last build starts with the native executable and the individual source files. It uses Bash and system utilities for file handling, comparison and signature checks. Each SATOR process runs with an empty `PATH`. Choose fresh output directories. The [native guide](opera/README.md#self-hosted-native-compiler) covers Linux, Windows, Swift, C, Wasm, PTX and Verilog.

For subsequent builds, keep a trusted native executable, the individual `.sator` modules and the generated `targets.sator`. The [SATOR-only rebuild](opera/README.md#rebuild-from-sator-files-only) compiles the source assembler, the compiler and its integer runtime. The [bootstrap measurements](benchmarks/native/bootstrap.md) separate compiler time, generated code size and application time.

## Tests and packages

Start in an empty directory. The library template defines `twice` and the application template includes a passing test. Use `sator init` to adopt an existing directory with `src/main.sator` or `main.sator`. Use `init --lib` for `src/lib.sator` or `lib.sator`.

```sh
sator new math --lib
sator test math
sator new answer
cd answer
sator add ../math
sator tree
```

In `main.sator`, call the imported function.

```ruby
def main() : U32
  twice(21)
end
```

Add these cases to `tests/main.sator`. Each line calls one entry with concrete inputs. The second case checks that doubling a word wraps at 2³².

```ruby
test "double a word" do
  twice(21) == 42
  twice(0) == 0
end

test "wrap at the word boundary" do
  twice(2147483648) == 0
end
```

```sh
sator check
sator test --list
sator test --filter wrap
sator test
sator run
sator build
```

`sator test` reads `tests/*.sator` and files such as `math_test.sator` beside a loaded local `math.sator`. For a single file, run `sator test math.sator`. Use decimal arguments, `true` or `false`, and brackets for a row of values such as `relu_layer([-1, 2]) == [0, 2]`. Tests use the same entry drivers, net limits and proof settings as `sator run`. A failure identifies the test, source line and call. An empty selection fails too. Use `--fail-fast` to stop after the first failed test.

Examples exercise specific inputs. To check a universal property, write a `law` and use TENET. Try [the adder test](examples/adder/tests/ripple.sator) with `sator test examples/adder` from the compiler checkout after [installing Lean](#proofs-and-circuits).

### Publishing a library

Commit the library, its manifest and vendored dependencies. From the clean repository root, preview the release and then push the tag to an existing GitHub repository using your Git credentials.

```sh
sator publish --github example/math --dry-run
sator publish --github example/math --index ../catalog
```

For version `0.1.0`, this validates the committed library and pushes only `v0.1.0` and its reachable Git history. Check the destination and history before publishing. A dry run skips remote checks. Omit `--index` for direct GitHub distribution. To contribute to a registry, use a local checkout of its catalog and submit the generated JSON file for review.

Consumers can use a trusted catalog checkout and optionally select a Git mirror.

```sh
sator add math@0.1.0 --index ../catalog
SATOR_GITHUB_MIRROR=https://mirror.example/git sator add math@0.1.0 --index ../catalog
```

See the [AREPO v1 index and mirror specification](research/packages.md#arepo-v1-index-and-mirrors).

### Reusing source packages

From the consuming project, choose a GitHub repository by owner and name. Both CLIs accept the same options.

```sh
sator add --github example/math@v1.0.0
arepo add --github example/math@v1.2.0
sator tree
```

Replace `example/math` with a repository containing a named, versioned SATOR library and a regular `sator.sator` at the root. Include its transitive dependencies in `vendor/`. No registry or publishing service is required. A tag is required. Git fetches only the named tag over HTTPS. To update, specify a newer tag. The command prints the resolved commit. The manifest pins the resulting source by version and checksum. Only import code you trust.

`sator add` copies the resolved library sources into `vendor/` and records the name, exact version and SHA-256 checksum in `sator.sator`. Commit both. Builds work offline after the original library moves. Run `sator add ../math` again to update the snapshot, or `sator remove math` to drop the direct dependency. To edit a different project, pass `--project DIR`. Definitions share SATOR's existing namespace. Use `require "math"` for files that already belong to the project.

### Installing commands

From the `answer` directory, install the host executable into a private prefix.

```sh
sator install --path . --root ../tools
sator install --list --root ../tools
```

Run `../tools/bin/answer` on Linux or macOS, or `..\tools\bin\answer.exe` on Windows. It prints **42**. Remove it with `sator uninstall answer --root ../tools`. Without `--root`, the install directory is `$SATOR_HOME/bin` or `~/.sator/bin`. Add that directory to your `PATH` to call installed commands by name.

An installation checks all requested products and publishes only the host binary. Use `--force` to replace a previously installed, unmodified command. Installation and uninstall refuse to overwrite or delete an edited command. Use `sator clean` to remove the current project's unchanged build outputs.

| Task | Command |
| --- | --- |
| Inspect resolved modules | `sator list` |
| Inspect dependencies, including shared packages marked `(*)` | `sator tree` |
| Read paths, checksums, proof settings and planned outputs as JSON | `sator metadata` |
| Get a JSON report and a failing exit code on test failures | `sator test --json` |
| Review syntax and options | `sator help test` and `sator help packages` |

See [package resolution and test semantics](research/packages.md) for limits and failure behavior.

## CPU benchmarks

The [native object comparison](benchmarks/native/README.md) measures eight scalar functions at four OPERA optimization levels against separately compiled LLVM code. It includes the raw Apple Silicon timings and the machine code sizes.

How long does the same loop take with one worker and with four? Each [kernel](benchmarks/kernels.sator) visits 2,097,152 rows and performs 128 steps per row. Bars show median elapsed time in milliseconds. The moving dots show the 12 individual runs. Each workload uses the same scale for both worker counts. Shorter bars are faster.

<p align="center">
  <img src="media/benchmark.gif" width="900" alt="CPU process times for SATOR, C, Rust and Go with one and four workers. The table below gives all median times for dot products, nearest point search and damped springs.">
</p>

**Median process time in milliseconds** on an Intel Xeon Platinum 8488C running Linux.

| CPU workload | Workers | SATOR | C | Rust | Go |
| --- | ---: | ---: | ---: | ---: | ---: |
| 8-bit dot products | 1 | 84.7 | 187.3 | 107.4 | 257.6 |
| 8-bit dot products | 4 | 22.1 | 48.0 | 27.9 | 67.1 |
| Nearest point in 2D | 1 | 186.4 | 272.7 | 234.6 | 418.4 |
| Nearest point in 2D | 4 | 46.9 | 69.7 | 60.0 | 108.5 |
| Damped springs | 1 | 255.5 | 979.5 | 974.5 | 977.5 |
| Damped springs | 4 | 65.1 | 247.9 | 246.7 | 247.9 |

Two warmup rounds preceded 12 timed rounds in balanced order across three seeds. Timing includes startup, computation and output. Compilation and [checksum validation](benchmarks/oracle.py) run outside the timer.

SATOR recorded the lowest median in all six configurations on this machine. The largest gap was in the spring simulation, where [OPERA groups independent rows](research/threading.md) while preserving the order of updates within each spring.

SATOR compiles these CPU kernels through `rustc`. The other implementations use C with GCC and OpenMP, handwritten Rust and Go. These measurements cover three numerical workloads on one machine. Small differences can change between runs.

[Reproduce the benchmark](benchmarks/README.md#reproduce) · [Read the measurement protocol](benchmarks/README.md#measurement-protocol) · [Inspect every sample](benchmarks/results.json)

For a single recursive input, the [CPU recursion benchmark](research/recursive-parallel.md#reproducing-the-cpu-measurements) compares one and four workers. It measures whole processes and repeated evaluations separately.

## GPU benchmarks

How should a GPU worker add two 64-bit words? On a Tesla T4, [SATOR workers](benchmarks/word_width/workers.md) using `U64` ran the addition loop faster than workers using two `U32` values and an explicit comparison for carry. Shift and XOR took almost the same time either way.

In a [second test](benchmarks/word_width/workers.md#control-with-explicit-ptx-carry), only the packed addition changed. With 513 iterations, the pair of PTX carry instructions took 27.3% and 27.6% longer than `add.u64` in two runs. A [separate CUDA C++ loop](benchmarks/word_width/README.md) favored the carry instructions. The result depends on the generated code around the operation.

CUDA events measure batched launches, including stores and any gaps between launches. Compilation, context creation and host transfers are outside the timer. See the [memory layout measurements](benchmarks/word_width/README.md#copy-layout-and-alignment), [test protocol](research/gpu-word-width.md) and [reproduction commands](benchmarks/word_width/workers.md#reproduction).

## Projects and targets

The project file is [sator.sator](sator.sator). Its build block declares what to produce without running shell commands.

```ruby
build do
  name "soma"
  version "0.1.0"
  source "examples/soma.sator"
  emit :binary, :object, :wasm, :verilog
end
```

`sator build` looks for `sator.sator`, then `main.sator`. Pass a directory to build another project. An explicit source path such as `sator build main.sator` bypasses the directory's manifest and its proof settings. Put `require "math"` at the top of a file to load a local `math.sator`. See [build settings](research/build.md) for contracts, targets and output names.

To cross-compile a pure scalar function, choose the target directly. The compiler writes these formats itself. Each explicit `-o` path must be new.

```sh
sator build examples/soma.sator --target linux-x64 -o soma-linux
sator build examples/soma.sator --target windows-x64 -o soma.exe
sator build examples/soma.sator --target macos-arm64 -o soma-mac
sator build examples/soma.sator --target swift -o soma.swift
sator build examples/soma.sator --target wasm -o soma.wasm
```

The default is `-O1`. Use `-O0` or `--no-opt` to disable optimization, or `-O2` and `-O3` for additional optimization. The last level on the command line wins. The translation certificate accepts the original two levels, `-O0` and `-O1`.

Use `def` for pure scalar functions and [dependent signatures](#dependent-types), `net def` for recursion and closures, `kernel def` for array programs and parallel loops, and `checked def` for [memory updates with contracts](#checked-memory-updates). Each example below is a separate module. Run `sator help tools` to explore the compiler stages.

## Interaction nets

The [starter program](examples/soma.sator) adds two unsigned words. If the sum wraps below the first input, the function returns the largest `U32`. The law expresses a property of every input pair.

```ruby
def soma_saturada(a : U32, b : U32) : U32
  total = a + b
  if total < a
    4294967295
  else
    total
  end
end

def main() : U32
  soma_saturada(40, 2)
end

law soma_nao_diminui(a : U32, b : U32)
  soma_saturada(a, b) >= a
end
```

Each wire has one consumer. When the program needs a value twice, a copy node supplies two wires. Here `a` feeds the addition and the overflow test. The switch chooses the result.

<p align="center">
  <img src="media/net.gif" width="900" alt="The net copies 40, adds 2 and compares 42 with 40. The false branch of the switch returns 42.">
</p>

```sh
sator run examples/soma.sator --entry soma_saturada -- 4294967295 1
sator net examples/soma.sator --no-opt
sator net examples/soma.sator
sator asm examples/soma.sator -o soma.sasm
sator run soma.sasm
```

The first command prints `4294967295`. The next two show the work behind `main` before and after optimization. Both inputs are constants, so the whole call folds to one word, `42`. Inspect `soma.sasm` to see the [assembly](research/assembly.md). Use `sator link` to [link modules](research/link.md) with explicit imports and exports.

Scalar methods use `Bool` and [unsigned words](research/widths.md) from `U1` to `U32`. Arithmetic wraps at the declared width. The x86-64 backend keeps live values in registers when possible and spills others into a private stack frame. The [allocator](src/native/reg.rs) can combine a comparison and its only switch into a compare and conditional move.

### Bit masks and comparisons

SATOR can remove a branch even when both inputs arrive at runtime. Save this as `infer.sator`.

```ruby
def main(x : U32, y : U32) : U32
  offset = (x & 15) * 4
  if offset <= (y | 60)
    offset & 63
  else
    0
  end
end
```

```sh
sator net infer.sator --no-opt
sator net infer.sator
sator run infer.sator -- 255 0
sator build infer.sator
```

`x & 15` keeps four bits, so `offset` ranges from 0 to 60 in steps of four. Setting the bits in `y | 60` makes it at least 60. The comparison always holds, and every possible bit of `offset` already fits in `63`. The optimized net keeps just the first AND and the multiply. It still accepts both arguments. The example prints **60**, right at the shared boundary. Changing `<=` to `<` makes that case return zero. See [how SATOR infers these bounds](research/inference.md).

### Recursion and functions

Use `net def` for recursive calls and first-class functions. Save this as `factorial.sator`. Only the selected branch runs, so recursion stops at zero.

```ruby
net def factorial(n : U32) : U32
  if n == 0
    1
  else
    n * factorial(n - 1)
  end
end
```

```sh
sator run factorial.sator --entry factorial --steps 1000 --nodes 1000 -- 6
sator asm factorial.sator -o factorial.sasm
sator reduce factorial.sasm --entry factorial -- 6
sator build factorial.sator --entry factorial -o fact
./fact 6
```

Each execution returns `720`. The [recursive runtime](research/dynamic.md) supports unary word functions and closures. It schedules calls on a work queue. Exhausting the step or node budget returns an error. The defaults are 1,048,576 interactions and 8,192 nodes. The [standalone build](research/dynamic-aot.md) uses `rustc`.

### Parallel recursion

One input can expose parallel work. Save this as `fib.sator`. The two recursive calls take different arguments. Each can start before the other returns.

```ruby
net def main(n : U32) : U32
  if n < 2
    n
  else
    main(n - 1) + main(n - 2)
  end
end
```

```sh
ROTAS_THREADS=4 ROTAS_NET_CPU_STATS=1 sator run fib.sator -- 17
opera ptx fib.sator --nodes 65536 -o fib.ptx
opera build fib.sator --target cuda --nodes 65536 -o fib-gpu
ROTAS_NET_GPU_STATS=1 ./fib-gpu 22
```

The CPU command returns **1597**. ROTAS distributes independent subtrees among up to four workers, including the caller. Short calls can finish on one worker. The [GPU build](#direct-gpu-assembly) returns **17711** for input 22. On a Tesla T4 that single call produced 256 subtrees. Each GPU thread traversed one subtree on a private stack. The joins consumed the answers in the original argument order. The optional statistics go to standard error.

The [CPU](research/recursive-parallel.md) and [GPU](research/recursive-gpu.md) share a check for independent calls on `U32` and `Bool`. A call that needs an earlier call's result in the same frame cannot run beside it. The CPU uses the graph reducer for these programs and for closures. Use `sator run --stats` or an explicit CPU budget to select that reducer. The GPU reports unsupported plans at compile time. Each schedule has its own peak storage requirement. The [CPU proof](proof/ForkExecution.lean) and [GPU proof](proof/RecursiveGpu.lean) cover traversal and accounting under the modeled operations.

With [Lean installed](#proofs-and-circuits), TENET can also check the schedule of this particular program.

```sh
tenet prove fib.sator
sator run fib.sator --verified -- 17
opera build fib.sator --target cuda --verified --nodes 65536 -o fib-verified
```

The [schedule certificate](research/fork-certificate.md) checks every reachable definition. It proves that independent calls can finish in any order and the join still reads the same results. In [recursive_net.sator](examples/recursive_net.sator), the join subtracts the right result from the left even if the right call finishes first.

Termination, available memory and the emitted machine code remain outside this proof. Verified CPU execution requires automatic scheduling, so omit `--stats`, `--no-opt`, `--steps` and `--nodes`. The GPU build accepts explicit budgets.

### Memory and ownership

The net runtimes reclaim storage without a tracing garbage collector. A [prepared scalar net](src/mir/net/prepared.rs) reuses a scratch slot after its last read. A recursive call graph lives in an [arena](src/arena.rs) owned by one execution. Handles carry a region and a generation, so a stale handle fails even after the runtime reuses its slot. See [ownership and reclamation](research/ownership.md) for the model and its limits.

## Proofs and circuits

Install [Lean](https://lean-lang.org/install/) at the version pinned in [lean-toolchain](lean-toolchain). Ensure `lean --version` reports **4.36.0**. SATOR runs Lean in a temporary directory. With Elan, run `export SATOR_LEAN="$(elan which lean)"` from the checkout in a POSIX shell to keep that version selected.

<p align="center">
  <img src="media/carry.gif" width="900" alt="Adding 15 and 1 propagates a carry through all four bits and returns 16.">
</p>

The [four-bit adder](examples/adder/ripple.sator) computes its result one carry at a time. A separate [contract](examples/adder/spec.sator) states the answer using five-bit arithmetic.

```ruby
law sum(x : U4, y : U4, cin : U1)
  ripple(x, y, cin) == U5(x) + U5(y) + U5(cin)
end
```

```sh
sator prove examples/soma.sator
tenet prove examples/adder
sator run examples/adder -- 15 1 0
opera build examples/adder --target linux-x64
```

The result is **16**. The law covers all 16 × 16 × 2 input combinations. `U1` through `U32` keep the low bits at the declared width. Widening the operands to `U5` before adding preserves the final carry.

The [adder project](examples/adder/sator.sator) declares `verify`. Its build checks the law and the scalar backend certificate before publishing the executable, object, Wasm, Verilog, PTX and proof files in `examples/adder/build/`. The combinational Verilog module `st_ripple` uses 32-bit ports and masks the narrow inputs. For FPGA synthesis, install Yosys and run the command below. See the [truth table tests](tests/truth_tables.rs).

```sh
tenet fpga examples/adder -o adder-ice40.v
```

TENET first verifies the scalar certificate, including the exact Verilog bytes. It then asks Yosys to synthesize for iCE40, reload the resulting netlist with its cell models and prove that no input makes its output differ from the original Verilog. The optional output is written only after both checks succeed. Yosys and its cell models are trusted. This does not establish timing, place and route, or physical behavior on a board.

Run `python3 tools/check_ice40.py target/debug/tenet` after `cargo build --locked` to check all 512 inputs against an independent sum in WebAssembly, RTL simulation and iCE40 cell simulation. The test uses Node, Icarus Verilog, Yosys and the pinned Lean version.

### A tensor row from SATOR source to GDSII

The [tensor engine example](examples/tensor_engine/README.md) builds a 64-pair binary dot product, compares 25 placements, checks the routed geometry and repairs three injected faults. The application runs entirely in SATOR. From the repository root, choose a new output file and run

```sh
sator run examples/tensor_engine/chip.sator opera/compiler.sator opera/scalar.sator -- --bytes -o row.zip examples/tensor_engine/cells.sator
```

Open the ZIP to inspect the RTL, GDSII, timing table, graphs and images. The timing model is educational. A companion experiment maps a ten-row engine to an iCE40HX8K and checks its pipeline schedules with Lean.

[![Animated preview of the tensor engine and its layout](examples/tensor_engine/results/overview.gif)](examples/tensor_engine/README.md)

### Independent source verification

Give TENET the original files and a separate evidence directory. Lean reads
the source and contracts again, reconstructs the linked scalar program and
checks the selected translation and all nine artifacts. The checker also
runs [without the Rust binary](research/independent-verification.md).

```sh
tenet evidence examples/soma.sator -o soma-evidence
tenet verify examples/soma.sator --evidence soma-evidence
tenet verify examples/soma.sator --evidence soma-evidence --result 42
sator run examples/soma.sator --verified
```

For a separate specification, pass `--contract spec.sator` to the producer,
verifier and runner. See [accepted syntax, guarantees and trust assumptions](research/independent-verification.md).

To review the compiler itself alongside a translation, supply its
[unified Wasm module](opera/README.md#one-compiler-module-for-three-wasm-targets)
with `--unified-wasm`. The [scalar](opera/README.md#unified-scalar-targets)
and [binary64](opera/README.md#unified-binary64-targets) examples check
a Linux ELF, PTX or Verilog file alongside the application Wasm.
Binary64 laws cover the supplied invocation.
[Universal arithmetic review](research/independent-verification.md#universal-binary64-arithmetic-translations)
checks [F64 chains](examples/chain64/main.sator) of up to 120 ordered
operations for every input pair. It supports addition, subtraction,
multiplication, division, negation, absolute value and square root,
plus direct minimum and maximum. It checks Wasm alone or with
a matching Linux x86-64 ELF, PTX or Verilog file. With the
[portable compiler](opera/README.md#portable-compiler-with-device-writers),
[`--all-targets ELF PTX VERILOG`](opera/README.md#checked-four-target-builds)
checks all four outputs and the compiler traces together in Lean. The
same option also supports linked scalar laws and a concrete binary64
invocation with contracts. Use `compile_sator.py --all-targets` to build
a checked directory with all four files. Add `--from-source` to build
the portable compiler in the same command, starting with Python, Lean
and the reviewed sources.

### What Lean checks

| Command | Purpose |
| --- | --- |
| `sator check` | Check syntax, names and types. Laws remain unproved. |
| `sator prove` | Prove declared laws and scalar fusion obligations, or the obligations of a physical theory. |
| `sator equiv` | Check the [scalar translation certificate](research/byte-equivalence.md) for the selected method. |
| `sator certificate` | Write the certificate for inspection without checking it. |
| `sator run --verified` | Check a scalar evaluation or a pure U32/Bool kernel result in Lean before printing it. Pure kernels require a separate contract. |
| `sator run --check-f64` | Compare a pure kernel's typed tree, Rust source and one observed CPU result with Lean. Any supplied laws are checked on those arguments only. |
| `sator build --verified` | Check scalar source, laws, translation certificate and exact output buffers in Lean before publication. |

Run `sator equiv infer.sator -o infer.lean` to check the optimization above and save the proof. The [certificate](proof/Artifacts.lean) starts from a linked, call-free scalar method and checks two distinct claims.

- **Same result for every valid input.** The original and optimized methods agree with the modeled backends on four result bytes in little-endian order. A Boolean encodes as zero or one. For x86-64, Lean [decodes the instructions](proof/RegisterBytes.lean) after [register allocation](research/registers.md), including stack spills. It checks the scalar body, the [private frame](proof/FrameSafety.lean) and the modeled [System V and Windows calling conventions](proof/Calling.lean).
- **Exact bytes within each format.** A second emitter in Lean reconstructs complete ELF and COFF [objects](proof/ObjectBytes.lean) (`.o` and `.obj`), Linux ELF and Windows PE [executables](proof/Startup.lean), the [WebAssembly module](proof/WasmBytes.lean) and the [C, PTX and Verilog text](proof/TextBytes.lean). It compares every byte with the compiler output for that same format, including file headers and padding.

For certified scalar Wasm builds, [OPERA’s SATOR backend](opera/README.md)
emits the complete module. Publication requires byte agreement with the
verified reference. This step requires a host Rust compiler.

The byte checks include startup and I/O code. The native execution proof stops at the scalar body and its modeled ABI. The loader, OS calls and actual I/O remain outside that proof. So do the source parser, external compilers and assemblers, linkers, drivers and physical hardware.

The current [proof generator](src/tenet/backends.rs) rejects a method if its parameter count plus the instruction counts of both schedules exceeds 512. The scalar certificate gives no general guarantee for foreign code, recursive nets, services or floating-point kernels. See the [evidence policy](research/README.md#evidence-policy).

### Checked memory updates

In [transfer.sator](examples/transfer.sator), a `checked def` moves an amount between two rows of `xs : MutVec(Point, n)`. A `Ptr(xs)` is an index into that specific vector. The caller must supply distinct indices. Only the two named fields may change.

```ruby
requires src != dst
writes xs[src].x, xs[dst].x
ensures xs[src].x == old(xs[src].x) - amount
ensures xs[dst].x == old(xs[dst].x) + amount
```

```sh
tenet prove examples/transfer.sator
sator run examples/transfer.sator -- 2 10,0,20,1 0 1 3
sator test examples/transfer.sator
```

The two rows start at `(10, 0)` and `(20, 1)`. The program prints **`7,0,23,1`**. Before running or building a checked procedure, TENET asks Lean to prove the postconditions and show that every other field keeps its original value. Arithmetic on the `x` fields wraps at 64 bits. [shift.sator](examples/shift.sator) also reads a `Vec(U64, n)` and updates nested fields across all rows.

Each worker owns a disjoint range of rows. The compiler [combines adjacent loops](research/indexed-schedule.md) that only read and update the current row. All workers finish before a statement that can observe another row. Use `--no-opt` to keep the loops separate. Set `ROTAS_THREADS` from 1 through 256 to limit the team and `ROTAS_CHECKED_STATS=1` to report its actual size on stderr. See [measurements and inputs](benchmarks/checked/README.md).

For large vectors, use [binary input and output](research/indexed-bytes.md). Pass `--raw` to the executable or use `sator run examples/transfer.sator -- --raw`. Write the row count, regions, indices and scalar arguments to stdin in declaration order as little-endian words. Output contains only the writable regions, in the same row and field order.

For an additional check of access bounds and write permissions, install `antt` and `antt-core` on Linux, set `SATOR_ANTT_LIB` to the AnTT library directory and run `tenet antt examples/shift.sator -o shift.antt`. These checks cover the [indexed memory model](research/indexed-memory.md). The source translation and native code generator remain trusted.

### Physical laws

In [capacitor.sator](examples/capacitor.sator), stored energy is `c × v² / 2`. Halving the voltage leaves a quarter of the energy. The checker tracks dimensions and generates obligations for the assumptions, witnesses, domains and conclusion. The deduction depends on the stated [physical model](research/physics.md).

Physical theories also need the pinned [Mathlib](lakefile.toml) environment. From the checkout, run the following once to fetch it and then check the law.

```sh
lake update
lake exe cache get
lake env sator prove examples/capacitor.sator
```

## Parallel kernels

A `kernel def` can use loops, arrays, tuples and mutable local state. The [borrow checker](research/kernel-hir.md) allows shared reads through `Array(T)` and requires exclusive access for `Mut(T)`. Parallel workers receive an index and read-only inputs. Here `par_sum` evaluates `term` at each index from 0 through 4095 and adds the results modulo 2³². Save this as `series.sator`.

```ruby
kernel def term(i : U32) : U32
  return i + 1
end

kernel def main() : U32
  return par_sum(4096, term)
end
```

```sh
sator run series.sator
sator build series.sator -o series
./series
```

Both executions print **8390656**. The CPU backend translates kernels to Rust and invokes `rustc`. Use `par_map` for an array of results or `par_sum` for a wrapping machine integer sum or an exact `Nat` sum. Workers own disjoint output chunks. The compiler can [group independent inputs](proof/Dispatch.lean) while keeping the operations within each input in order.

Native CPU kernels support `exp(x)` (natural exponential) and `log2(x)` (base-two logarithm) on `F32` and `F64`. The result keeps the input width. These operations use the Rust host math implementation and may differ in the last bits across platforms. `log2(0.0)` gives negative infinity and negative arguments give NaN. This support is limited to the CPU kernel backend.

Set `ROTAS_THREADS` from 1 to 256 to cap the [CPU worker count](research/threading.md). By default the runtime uses available parallelism up to 256. Nested maps run locally, and small jobs like this sum can run on one worker.

### Signed integers and natural numbers

Use `I32` and `I64` for signed arithmetic. Bare integers take their width from the surrounding expression. A bare positive integer assigned to a local defaults to `U32`. In an ordinary `def`, a bare negative integer defaults to `I32`. Use `-12i32`, `-12i64` or `12nat` to choose the type explicitly. Convert between typed variables explicitly.

```ruby
def clamp_delta(sample: I64, reference: I64, limit: I32): I64
  delta = sample - reference
  bound = I64(limit)
  min(max(delta, -bound), bound)
end

def main(sample: I64, reference: I64): I64
  clamp_delta(sample, reference, 2048)
end
```

```sh
sator run examples/integers.sator -- -12 8
sator build examples/integers.sator -o delta
./delta -3750 0
```

The first run prints **-20** and the executable prints **-2048**. Signed arithmetic wraps at the word width, including the absolute value of the signed minimum. Division rounds toward zero and fails on a zero divisor. Right shifts preserve the sign. [WebAssembly](research/signed-wasm.md) supports pure scalar integer methods. [GPU kernels](research/signed-gpu.md) support signed values in workers and reductions.

Use `Nat` on the CPU for [exact nonnegative integers](research/numeric-types.md). Values grow as memory permits. Subtraction stops at zero. A conversion to a machine integer fails if the value is too large, and a negative value cannot be converted to `Nat`. Use `U32(n)` to check a count explicitly. Scalar results print in decimal. `Nat` has no raw vector format, Wasm or GPU lowering.

### Proofs by induction

In [induction.sator](examples/induction.sator), a kernel claims that the sum of the first `n` odd numbers plus an offset equals `n * n + offset`, with all arithmetic modulo 2³².

```ruby
kernel def odds(n: U32, offset: U32): U32
  law square : odds(n, offset) == n * n + offset by induction n
  if n == 0
    return offset
  end
  return odds(n - 1, offset) + 2 * n - 1
end
```

```sh
tenet prove examples/induction.sator
tenet lean examples/induction.sator
sator run examples/induction.sator
```

`check` type-checks the claim. `prove` checks it with Lean 4.36.0. `lean` prints the proof script. Before running or emitting code, OPERA requires all the induction proofs to pass and replaces each proved recurrence with its closed form. The example prints **144**.

The first parameter is the induction index. The base case tests equality with zero. The step calls the same method once on the predecessor, keeping the remaining arguments fixed. All parameters and the result share one type, either plain `U32` or `Nat`. Expressions can use literals, parameters, addition, subtraction and multiplication. The [word](proof/Induction.lean) and [natural number](proof/NaturalInduction.lean) theorems prove existence and uniqueness of the result in their respective recurrence models. The [translation](src/kernel/induction.rs), other methods and machine code remain outside this proof.

[natural.sator](examples/natural.sator) proves the exact version of the same recurrence. Its offset is 2⁶⁴. Run `sator run examples/natural.sator -- 18446744073709551616` with Lean available. The result is **340282366920938463481821351505477763072**. The executable computes the proved expression directly and needs no Lean installation at runtime.

### Dependent types

In [matrix_index.sator](examples/matrix_index.sator), the type of `data` depends on the dimensions passed to `at`. The two `Fin` arguments give the checker enough information to prove that the flattened address lies inside the matrix.

```ruby
def at(rows: U32, width: U32, data: Vec(I64, rows * width), r: Fin(rows), c: Fin(width)): I64
  data[r * width + c]
end
```

```sh
sator check examples/matrix_index.sator
tenet prove examples/matrix_index.sator
sator run examples/matrix_index.sator -- 4 8 3 6
```

The example fills a matrix with the linear index minus 20. Row 3 and column 6 select element 30, so it prints **10**. The call is guarded by `row < rows && column < width`. Changing either strict comparison to allow equality or changing the stride to `rows` fails type checking.

#### Length-indexed vectors

Both `def` and `kernel def` accept `Fin(n)` for an index below `n`, `Vec(T, n)` for exactly `n` elements and `MutVec(T, n)` for an exclusive mutable parameter. A dimension can use decimal literals, stable plain `U32` parameters, `len(xs)` for a plain array parameter, parentheses, addition and multiplication. Use `U32(x)` to convert a `Nat` count with a range check.

The checker tracks sizes through calls, buffers and parallel maps. It uses branch conditions, counted loops, worker indices and successful unsigned remainders to prove bounds. A local buffer returned as a vector needs a proof for each direct read and write during construction. In [vector.sator](examples/vector.sator), changing `a[i]` to `a[i + 1]` fails the check.

#### Dependent pairs

[finite_pair.sator](examples/finite_pair.sator) returns a size together with an index known to fit it. For a stable pair `p`, a caller can use `p.1` wherever an index below `p.0` is required.

```ruby
def wrap(n: U32, offset: U32): Sigma(k: U32, Fin(k))
  pack(n, offset % n)
end
```

Run `sator run examples/finite_pair.sator -- 7 23` to get **2**. The caller handles size zero before attempting the remainder. An ordinary two-word tuple carries no bound.

#### Checking the evidence

`sator check` checks the types and reports the number of dependent obligations. `tenet lean` shows the generated proof. `tenet prove` checks these obligations and any induction laws with Lean 4.36.0. Use `emit :proof` in a build file to save a checked script. The [proofs](proof/DependentTypes.lean) cover local bounds and shape equations under the supplied premises. They rely on the compiler to translate the program and its control flow correctly.

Native CPU, CUDA C++ and [direct PTX](research/gpu-dimensions.md) check computed dimensions for `U32` overflow at each method entry. Runtime array bounds checks remain in place. The CLI checks incoming finite indices. The [current rules](research/dependent-types.md) can reject safe programs when they cannot derive the required bound.

The [row dot product example](examples/row_dot.sator) uses a flat 33 × 129 matrix and an index of type `Fin(rows)` per worker. Both commands below produce a program that prints **63525**. The second requires the [GPU toolchain](#direct-gpu-assembly).

```sh
sator build examples/row_dot.sator -o rows
sator build examples/row_dot.sator --target cuda -o rows-gpu
```

Device helpers check dimensions only when called. A failed worker reports an error before the host reduces the result or passes a retained array to another worker. A launch with zero elements never enters a worker.

### Binary kernel output

A native CPU kernel with scalar inputs can return `Array(T)` or a length-indexed `Vec(T, n)` with elements of type `U32`, `U64`, `I32` or `I64`. Save this as `words.sator`.

```ruby
kernel def sample(i : U32) : U32
  return i + 1
end

kernel def main(n : U32) : Vec(U32, n)
  return par_map(n, sample)
end
```

```sh
sator run words.sator -- --raw 3 > direct.bin
sator build words.sator -o words
./words --raw 3 > built.bin
cmp direct.bin built.bin
```

Pass `--raw` before the scalar arguments. Both commands write the words 1, 2 and 3 as twelve little-endian bytes. The [output stream](research/kernel-output.md) contains no length prefix or trailing newline. An empty vector produces zero bytes. Check the exit status before using the file because a failed write can leave a partial result.

[Meridian](examples/meridian/README.md) traces a scene of rotating brass rings over a tidal sea. Each pixel is a packed RGBA word returned by a CPU kernel.

[![Frame 63 of Meridian, with illuminated rings reflected in the sea](examples/meridian/meridian.webp)](examples/meridian/README.md)

### 64-bit words

Kernels accept [64-bit words](research/kernel-wide.md) in scalars, tuples and vectors. Write `4294967296u64` for an explicit `U64` literal or use `U64(x)` for a numeric conversion. Counts and indices stay `U32`. Use `bits64(x)` to inspect the bits of an `F64` as one `U64`. The [CPU and GPU tests](tests/u64.rs) cover wide arithmetic, conversions and reductions.

### Binary64 and recursive sums

Use `F64` in kernel parameters, results, tuples and buffers. Write `1.0000000000000002f64` to parse directly at binary64 precision. Unsuffixed decimal literals are `F32`. Use `double(x)` to widen a `U32` or `F32`, `float(x)` to narrow and `word(x)` for a saturating conversion to `U32`. Mixed-width arithmetic requires an explicit conversion. `as_double(lo, hi)` reconstructs a value from two words. `bits_lo` and `bits_hi` expose its bits, with NaNs normalized to `0x7ff8000000000000`. GPU workers store two words per double. Floating-point remainder is CPU-only.

```sh
sator run examples/f64.sator
opera ptx examples/f64.sator -o f64.ptx
sator run examples/recursive_sum.sator
```

To check a recursive CPU call, supply the [triangular number contract](examples/checked64/spec.sator).
The result is `33153`. Lean replays this invocation using integer arithmetic.
Use `--target wasm` to build a standalone module for these pure kernels.
[Binary64 evidence](research/independent-verification.md#binary64-kernels)
covers the Rust translation and, with `--wasm FILE`, the exact module bytes.
The [standalone reviewer](opera/README.md#standalone-binary64-translation)
can check a Wasm file directly from the source, contract and observation.
The [binary64 Linux writer](opera/README.md#binary64-linux-x86-64)
emits a static x86-64 executable. Lean checks every byte and replays
the decoded instruction groups for that invocation.
The [binary64 PTX writer](opera/README.md#binary64-ptx) uses that module
as its intermediate. Lean checks the entire PTX file and evaluates the
register schedule for the supplied inputs. The [binary64 Verilog writer](opera/README.md#binary64-verilog)
generates a sequential circuit with an instruction ROM and bounded recursion.
Lean also checks the complete Verilog file and replays the ROM. Physical devices
and synthesis tools remain outside these proofs.

```sh
sator run examples/checked64/tree.sator --check-f64 --contract examples/checked64/spec.sator -- 257 1.0000000000000002
```

The [precision example](examples/f64.sator) returns 65537. The [recursive example](examples/recursive_sum.sator) returns 2147778563. OPERA recognizes a balanced sum over a wrapping `U32` interval, preserves the original base case and dispatches independent leaves with ROTAS. The [Lean proof](proof/RecursiveSum.lean) covers the split and reordered modular sum for total leaf functions. The [compiler pass](src/kernel/recursive.rs) only matches the exact split, addition and unchanged read-only captures.

### Ordered recursive trees

In [ordered_tree.sator](examples/ordered_tree.sator), the left and right calls change their arguments and terminate at different depths. ROTAS can run both calls concurrently and still subtract the right result from the left. With one or more workers this example prints **2058**.

```sh
ROTAS_THREADS=4 sator run examples/ordered_tree.sator
opera ptx examples/ordered_tree.sator
```

On the CPU, OPERA can split two direct recursive calls under an eager binary operator, `min` or `max`. It requires read-only arguments without further calls. Each branch gets a share of the worker count. Short-circuit operators and mutable captures retain sequential evaluation.

The [GPU pass](src/kernel/recursive/tree.rs) accepts scalar results and a decreasing first `U32` argument, with a base case of `n == 0`, `n <= k` or `n < k`. Each branch divides by a constant greater than one or subtracts a positive constant that cannot underflow. A map computes paths in parallel and subsequent maps combine neighbours in the original order. The host splits deeper trees into subtrees of at most 16 levels. [The proof](proof/OrderedTree.lean) covers the worker bound, termination measure and ordered result for a finite tree under the same scalar semantics. See [limits and assumptions](research/recursive-trees.md).

### Direct GPU assembly

Use the same file to target an NVIDIA GPU. Device workers require bounded private storage, read-only inputs and a call graph without recursion or nested parallel launches.

```sh
sator ptx series.sator -o series.ptx
sator cubin series.sator -o series.cubin
sator build series.sator --target cuda -o series-gpu
```

SATOR emits [PTX directly](research/worker-ptx.md) on the CPU. `ptxas` assembles the device image. The [host executable](research/worker-host.md) embeds that image and loads it through the CUDA Driver API. The `sator sass` command uses `nvdisasm` to inspect assembled instructions.

On Linux the GPU build needs a C++17 compiler, CUDA headers, `ptxas` on your `PATH` and the driver library. Set `CUDA_HOME` to the toolkit directory. Running the executable requires a GPU compatible with the assembled image. The default target is `sm_75`. Set `gpu :sm_80` in a build block to target SM 8.0, for example.

For eligible private arrays, SATOR [packs values](research/compact-buffers.md) into one or sixteen bits when it can bound every write. The host can also [download results directly](research/host-download.md) into a destination buffer. For many inputs to one pure function, see [scalar batches](research/scalar-gpu.md).

## Tensors

Save the following as `layer.sator`. The compiler checks the matrix dimensions before execution. The layer multiplies the input by the weights, adds the bias and applies ReLU.

```ruby
def layer(x : Tensor(F32, 1, 2), w : Tensor(F32, 2, 2), b : Tensor(F32, 1, 2)) : Tensor(F32, 1, 2)
  relu(add(matmul(x, w), b))
end
```

```sh
sator tensor layer.sator -- 2,-1 3,1,2,4 1,0
```

Each argument is one row-major matrix. The output is **`5,0`**. [Tensor methods](research/tensors.md) support fixed two-dimensional shapes, broadcasting, transpose and row or column sums. Use either `F32` or `F64` throughout a method.

Build the [double-precision example](examples/tensor64.sator) as a [native executable](research/tensor-native.md) with `rustc`. The first element of `x` differs from 1 by one binary64 step. Multiplication by 2⁵² and cancellation yield `1` in the first row and `0` in the second.

```sh
sator build examples/tensor64.sator
./examples/build/tensor64 1.0000000000000002,1,1,2 4503599627370496,-4503599627370496 0
```

On Windows, run `.\examples\build\tensor64.exe`. Both CPU and [GPU executables](research/tensor-program.md) accept comma-separated arguments or `--raw`. In raw mode they read packed little-endian values from standard input in declaration order and write only the result to standard output. This example reads 56 bytes and writes 16.

The [PTX backend](research/tensor-ptx.md) can fuse the layer while rounding multiplication and addition separately. Build a GPU executable with an embedded device image, inspect the PTX or export a [CUDA library](research/tensor-driver.md) with a host C interface.

```sh
sator build examples/tensor64.sator --target cuda -o layer-gpu
sator ptx layer.sator -o layer.ptx
sator lib layer.sator --target cuda -o liblayer.so
```

With Lean installed, build a verified [WebAssembly module](research/tensor-wasm.md). The optional second command checks an existing module directly against a single source file without a build header.

```sh
sator build examples/tensor64.sator --target wasm --verified -o layer.wasm
tenet verify examples/tensor64.sator --tensor --wasm layer.wasm
```

Copy the same 56 input bytes to offset zero in the exported memory. Call `run(56)` to get the byte offset of the result. To produce a native executable, Wasm module and Lean proof together, put `emit :binary, :wasm, :proof` and `verify` on separate lines in the [manifest](research/build.md).

Lean reconstructs the plan and compares every Wasm byte with a [second encoder](proof/TensorWasm.lean). The [agreement proof](proof/TensorPortable.lean) covers the result bytes of the CPU, CUDA and Wasm models under strict [binary32](research/tensor-bytes.md) or [binary64](research/binary64.md) arithmetic and successful device operations. Native compilers, Wasm engines and physical hardware remain outside the proof.

## Services and libraries

Save this as `api.sator`. The route binds query fields by name to typed arguments.

```ruby
get "/sum" => sum

def sum(x : U32, y : U32) : U32
  x + y
end
```

Run `sator serve api.sator` and request `http://127.0.0.1:8080/sum?x=40&y=2`. The response is `{"result":42}`. GET reads the query string. POST accepts form-encoded fields up to a 64 KiB body. Use `sator build api.sator -o sum-server` for a standalone [HTTP service](research/service-build.md) built with `rustc`. See [request limits](research/backend.md) before deployment.

Both `serve` and the built executable wait in a blocking `accept`. Set `--workers` on `serve` or `build` to choose 1 through 64 workers (default 4). The [pending queue](research/service-admission.md) holds `max(32, workers)` connections. When full, the server tries to return HTTP 503. The Rust library's `Service::serve` keeps one pending slot per worker and checks a stop flag even when idle.

The [fleet example](examples/fleet/README.md) checks delivery distance, range and pricing with three HTTP routes and five source laws.

To call SATOR from C or Rust, generate a header, Rust bindings and a shared library. These Linux commands export `st_soma_saturada`.

```sh
sator header examples/soma.sator --entry soma_saturada -o soma.h
sator rust examples/soma.sator --entry soma_saturada -o soma.rs
sator lib examples/soma.sator --entry soma_saturada -o libsoma.so
```

Shared libraries require a C toolchain for the target. The driver supports `.so` on Linux, `.dll` on Windows and `.dylib` on macOS. To call existing code from SATOR, declare `extern c` or `extern rust` functions with a C ABI and supply trusted objects with `--link`. Use `extern sator` for a [typed scalar object](research/objects.md). See [foreign calls and exports](research/interop.md) for the ABI and safety requirements.

## Development

```sh
cargo test --locked
cargo build --locked
python3 tools/check_induction.py
python3 tools/proofs.py --core
lake env python3 tools/proofs.py
```

The Rust crate forbids `unsafe` code. Generated foreign bindings and externally linked objects require their own review. The [audit tool](tools/proofs.py) checks theorem dependencies. Use `--core` for Lean-only modules or the Lake environment for the full audit. Browse [research](research/README.md), [compiler sources](src/), [tests](tests/) and [examples](examples/) to follow a feature from design to execution.

### Releasing SATOR

Choose **Actions → Release → Run workflow** on `main` and leave `publish_tag` empty for a preview. The [workflow](.github/workflows/release.yml) builds all four hosts in parallel, tests the extracted archives and keeps the downloads for seven days. Previews on `main` warm the cache for tags on the same commit. Every run repeats the bootstrap and smoke tests.

To publish, commit the release version in `Cargo.toml` and the updated `Cargo.lock`. Push a matching tag on that commit, for example `v0.1.0` for version `0.1.0`. To retry publication with the current workflow, run it from `main` and enter the existing tag in `publish_tag`. Each platform builds the same tagged commit. Once all builds pass, the workflow attaches the four native archives, the Wasm kit and `SHA256SUMS`. A version such as `0.2.0-rc.1` produces a prerelease.
