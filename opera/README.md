# Compiling OPERA with SATOR

## Self-hosted native compiler

The [native driver](native/driver.sator) reads arguments, type checks the
program and writes the target artifact. The compiler itself is a program
in the integer kernel dialect. Its build input is one SATOR file assembled
from the [module manifest](modules), the [native modules](native/) and the
runtime text needed by generated programs. Start in the repository root
and use new output paths throughout.

### From a native OPERA executable and the repository sources

On Apple Silicon or Linux x86-64, start with a trusted self-hosted
executable from a matching revision. The [rebuild script](../tools/rebuild_native.sh)
uses Bash, file and checksum utilities, and `codesign` on macOS. Each
compiler and source assembly process runs with an empty `PATH`. You can
leave the Rust toolchain, Python, Node, Swift, Lean, the seed and the
previously assembled compiler source out of this build.

```sh
bash tools/rebuild_native.sh ./previous/opera target/rebuilt -O1
PATH= target/rebuilt/opera run examples/soma.sator
```

When upgrading from a compatible earlier compiler with a different code
generator, use `bash tools/rebuild_native.sh --upgrade ./previous/opera target/upgraded -O1`.
This first builds a compiler from the current sources with the previous
generator. The new compiler then starts the three generations compared
by the normal check. The original executable stays untouched.

The [assembler](../tools/assemble.sator) is itself a SATOR program. It
reads the manifest, applies function renames in order and sorts native
modules by filename. It packs runtime text in a separate pass to stay
within the 64-file limit. Both passes use the same file protocol as OPERA.
To inspect these first steps on Apple Silicon, run the following commands
with a fresh set of paths. On Linux, substitute `linux-x64` for the target.

```sh
PATH= ./previous/opera bootstrap opera/text.sator tools/assemble.sator --target macos-arm64 -o assemble
PATH= ./assemble pack opera/modules opera/c/*.c opera/swift/*.swift opera/runtime/* opera/fpu64.v opera/rtl64.v -o templates
PATH= ./assemble join opera/modules opera/*.sator opera/native/*.sator templates -o joined.sator
cmp joined.sator target/rebuilt/opera.sator
PATH= ./assemble core opera/modules opera/*.sator -o compact.sator
PATH= ./assemble full opera/modules opera/*.sator -o portable.sator
```

The script compares three native generations, recreates the assembler
and the source from the first generation, and builds both the small
and full Wasm compilers. It compares the cross-compiled artifacts and
checks that the final executable runs the example and prints `42`.
For an independent starting point use the Lean seed below. Equality of
the artifacts checks reproducibility. TENET separately reviews the
translations within its supported profiles.

### Rebuild from SATOR files only

Take a trusted native executable and `targets.sator` from the previous
build. Keep the paths `tools/assemble.sator`, `opera/*.sator`,
`opera/native/*.sator` and `opera/runtime/*.sator`. Run the commands
below from that source tree on Apple Silicon. Here `bin/opera` is the
trusted executable. On Linux x86-64 use the corresponding executable and
`--target linux-x64`. The shell expands paths and `cmp` verifies the result.

```sh
PATH= bin/opera bootstrap opera/text.sator tools/assemble.sator --target macos-arm64 -o assemble
PATH= ./assemble self targets.sator opera/*.sator opera/native/*.sator opera/runtime/*.sator -o joined.sator
PATH= bin/opera bootstrap joined.sator --target macos-arm64 -o next
PATH= ./next bootstrap joined.sator --target macos-arm64 -o again
cmp next again
PATH= ./again run examples/soma.sator
```

The example program is optional. A matching compiler built with the
default `-O1` must also agree with `next`. When starting with an older
generator, compare the second and third new generations instead.

`targets.sator` holds the module list in comment lines and SATOR methods
that write target syntax, including the C and Swift host adapters and
device templates. The `self` command reads the current runtime sources
separately, so edits to `heap.sator`, `words.sator` and `arrays.sator`
take effect on the next build. To refresh the target templates after a
manifest or foreign syntax change, use the full checkout and a fresh path.

```sh
PATH= ./assemble emit opera/modules opera/c/*.c opera/swift/*.swift opera/runtime/* opera/fpu64.v opera/rtl64.v -o targets.sator
```

The regular rebuild compares the source produced by `self` with the
independent `pack` and `join` path. The isolated checkout test also
rebuilds the native executable with only OPERA and `.sator` files present.

### From a Cargo build

```sh
cargo build --locked --bins
target/debug/opera bootstrap --source -o opera.sator
target/debug/opera bootstrap --target macos-arm64 -o opera-arm64
PATH= ./opera-arm64 bootstrap opera.sator --target macos-arm64 -o second
PATH= ./second bootstrap opera.sator --target macos-arm64 -o third
cmp opera-arm64 second
cmp second third
```

Substitute `linux-x64` on Linux or `windows-x64` on Windows x64 and
use `.exe` filenames there. `--native` on the Cargo command is shorthand
for `--target linux-x64`. With no target, Cargo's `opera bootstrap` writes
the small seed Wasm. The autonomous compiler uses `linux-x64` by default,
including when it runs on the Mac. Select the host target explicitly.

### From the small Wasm seed

Use a trusted `seed.wasm` matching [compiler.sator](compiler.sator).
Generate one with `target/debug/opera bootstrap -o seed.wasm` or follow
the Lean procedure [below](#standalone-compiler) and use its `compiler.wasm`.
The small compiler builds the assembler and its own `compile_large`
entry. The latter compiles the assembled program, including the file driver.
The resulting native compiler must reproduce the assembler Wasm, the
seed and the full compiler Wasm exactly.

On Apple Silicon the [build script](../tools/build_apple.sh) uses Swift's
JavaScriptCore framework as a Wasm host. It needs Bash, the Apple command
line tools and the seed. It verifies the rebuilt seed, the
ad hoc signature, three native generations and the Wasm round trip. It
also compares the artifacts emitted by the Wasm and native compilers.

```sh
bash tools/build_apple.sh seed.wasm opera-local -O1
cd opera-local
shasum -a 256 -c SHA256SUMS
PATH= ./opera run ../examples/soma.sator
PATH= ./opera bootstrap opera.sator --target macos-arm64 -o next
cmp opera next
cd ..
```

The package contains `opera`, `opera-linux-x64`, `opera-windows-x64.exe`,
`opera.swift`, `opera.c`, `opera.wasm`, `opera.sator`, `targets.sator` and `seed.wasm`.
The executable needs only the input files. It uses no external assembler,
linker, compiler or language runtime to rebuild the Mach-O image.

On Linux x86-64, [Node](../tools/native.mjs) hosts the same first step.
The package puts the Linux executable at `opera` and the Mac image at
`opera-macos-arm64`. Subsequent builds use only the native compiler.

```sh
bash tools/rebuild_native.sh --seed seed.wasm target/first
bash tools/rebuild_native.sh target/first/opera target/second
cmp target/first/SHA256SUMS target/second/SHA256SUMS
(cd target/second && sha256sum -c SHA256SUMS)
```

### Targets and commands

In this section `./opera` is the self-hosted executable. It joins up to
64 explicit source paths with LF separators. `check` type checks the
source, including the supported scalar laws. It never proves a law.
`run` interprets a scalar entry with decimal arguments after `--`.

| `build --target` | Product | `bootstrap` | `obj` for scalar functions |
| --- | --- | --- | --- |
| `macos-arm64` | Mach-O, Darwin ARM64, ad hoc signed | Yes | Mach-O |
| `linux-x64` | ELF64, System V | Yes | ELF64 |
| `windows-x64` | PE32+, Windows x64 | Yes | COFF |
| `wasm` | Wasm module | Yes | |
| `swift` | Swift source | Yes | |
| `c` | C11 source | Yes | |
| `ptx` | PTX 7.0 | | |
| `verilog` | Combinational scalar or sequential kernel RTL | | |

```sh
./opera run examples/recursive_sum.sator --entry total -- 1 101 2
./opera obj examples/soma.sator --entry soma_saturada --target macos-arm64 -O3 -o sum.o
otool -tvV sum.o
./opera build examples/soma.sator --target swift -o sum.swift
swiftc sum.swift -o sum
./sum
./opera lib examples/soma.sator --target c --entry soma_saturada -o libsum.c
./opera ptx tests/native/arrays.sator --entry main -o sums.ptx
./opera verilog tests/native/arrays.sator --entry main -o sums.v
```

`obj` exports `st_NAME` for C callers and a typed `stl_` alias. Darwin
adds its leading underscore. Inspect the linked Swift and C examples in
[the object tests](../tools/check_native_objects.py). `x86` writes the
raw System V scalar body. `lib --target swift` and `lib --target c` emit
source with a C ABI export. Use `build` to include the command-line driver.

The integer kernel dialect supports loops, calls, recursion, lazy Boolean
operators, checked arrays and mutable loans. In CPU executables and the
Swift and C programs, an `Array(U32)` argument names a byte file. Array
results use `--raw` for little-endian words or `--bytes [-o FILE]` for a
nonempty byte vector. The interpreter accepts scalar entry arguments and
results or Unit. Internal arrays work in either case. Binary64 kernels
use unsigned decimal representations of the raw IEEE 754 bits at the
autonomous command line. Use `--binary64` to select that profile explicitly.

For integer kernels PTX accepts column-major inputs, an output pointer
and a lane count. Each active thread has a private 4096-word arena when
needed. The [sequential RTL](runtime/kernel.v) reads one argument at a
time through `arg_index` after a `start` pulse. Read `trap` and `result`
when `done` is asserted. It has 1024 stack words, 64 saved calls, 4096
arena words including the allocator reservation, a 32768-address ROM and
a 100 million cycle bound. Both device interfaces require scalar entry
arguments and scalar or Unit results. The scalar and binary64 device
writers retain their separate interfaces.

### Integer runtime

The compiler uses the [arena allocator](runtime/heap.sator) and
[decimal argument and output routines](runtime/words.sator) directly
in its interpreter. The [native linker](native/runtime.sator) checks
the same SATOR sources as private modules and emits their bodies through
the selected backend. Applications can use the same method names. The
CPU writers omit unused routines. Native images reserve two metadata
words outside the 94 MiB available for array lengths and elements.
Allocation checks the remaining capacity before adding a length and
relies on fresh zero-filled pages for zero initializers.

The [array file protocol](runtime/arrays.sator) handles byte files and
array results. Operating-system adapters supply argument strings, storage,
file operations and process exit. Generated C and Swift programs use
the translated SATOR integer routines with target-specific storage and
I/O. Binary64, PTX and RTL retain their own interfaces described above.

### Optimization and limits

`-O1` is the default. `-O0` and `--no-opt` select the baseline. The last
flag wins. Level one simplifies constants, propagates bit and range facts,
eliminates dead scalar instructions and selects direct shifts and small
immediates. The CPU emitters cache operands, branch on comparison flags
and fold [repeated Unit calls](native/repeat.sator) into loops over literal
tables. C and Swift share that run detector. ARM64 passes small argument
lists in registers and preserves live locals across recursive calls.
Level two also removes unused kernel methods, favors frequently accessed
loop variables in saved registers and shortens local increments. Level
three recognizes typed rotation helpers, fused arithmetic and a bounded
class of affine scalar functions. [Specialization](native/domain.sator)
checks each combination of the observed input bits within its budget.
The [object benchmark](../benchmarks/native/README.md) reports each level.
See also the [native rebuild and runtime measurements](../benchmarks/native/bootstrap.md).

The native file request is limited to 524287 words including arguments,
with fewer than 65536 argument bytes. The large kernel reader allows
1024 methods and 64 parameters. Individual writers have additional
size limits. Use a fresh Wasm instance per request. A successful rebuild
establishes reproducibility for those bytes. It is not a proof of the
new code generators. The Cargo host still handles the wider language,
including dynamic nets, parallel operators, tensors, manifests, services,
external linking and TENET. Use its reviewed translation paths for
`--verified`. The autonomous driver rejects verifier options.

### Reproduction tests

```sh
python3 tools/check_native.py --seed seed.wasm
python3 tools/check_native.py --opera target/debug/opera
python3 tools/check_native_gpu.py ./opera
```

The first two are alternatives. The second additionally compares the
Cargo stage. Each run checks all four levels, three generations, all
16 pairs of optimization levels, CLI behavior, linked objects, numerical
results and generated C. It compares the SATOR and Python assemblies of
all three profiles, including a reversed file list and rejection cases.
Linux and macOS also rebuild in two isolated directories, one starting
from the seed and one containing only the native executable and sources.
macOS additionally checks the Swift compiler and ABI.
The device tests exercise a PTX interpreter and check ROM destinations.
When installed, `ptxas` assembles PTX and Icarus Verilog runs the kernel
testbenches. The last command requires a CUDA device and driver.

On Linux x86-64 with Wine available, pass the native Linux executable
to the [PE test](../tools/check_native_wine.py). You can specify a
different Wine loader with `--wine /path/to/wine64`.

```sh
python3 tools/check_native_wine.py target/first/opera
```

This test runs the generated Windows compiler under Wine, exercises
Unicode paths and exclusive file creation, and checks scalar and binary64
executables. It compares three PE generations at each level, all 16
level pairs, the assembled source and the seed. It also compares the
Mach-O, ELF, Wasm, Swift and C outputs against the Linux compiler.
The Windows CI job runs `check_native.py` directly on Windows.

## Standalone compiler

[compiler.sator](compiler.sator) reads its own source, collects signatures,
checks names, types and array access, and emits a complete Wasm module.
To build the first generation from source, use Python and Lean 4.36.0.
No existing OPERA binary, Node installation, Rust toolchain or compiled
proof files are needed for this step. Output paths must be new.

```sh
export SATOR_LEAN="$(elan which lean)"
python3 tools/seed.py opera/compiler.sator -o compiler.wasm
```

[KernelSeed](../proof/KernelSeed.lean) executes the SATOR compiler on its
own source in the Lean machine, compares its output with the canonical
translation, decodes the result and runs the self-host check below.
`seed_sound` proves that the generated data passes replay and conversion
to bytes preserves each value. The launcher publishes only an accepted
module. This route trusts the reviewed Lean reader, interpreter, kernel,
Lean execution, Python launcher, private staging directory and file I/O.

The [isolated test](../tools/check_lean_seed.py) starts with empty PATH
and no Wasm, Rust or compiled Lean files in the work directory. It later
compares the output with the Rust bootstrap and the next generation from
Node. The Rust route is also available through `opera bootstrap --verified`.

After obtaining `compiler.wasm`, the [Node driver](../tools/opera.mjs)
passes bytes to the Wasm compiler. The module imports nothing.

```sh
node tools/opera.mjs compiler.wasm opera/compiler.sator -o second.wasm
node tools/opera.mjs second.wasm opera/compiler.sator -o third.wasm
cmp compiler.wasm second.wasm
cmp second.wasm third.wasm
node tools/opera.mjs third.wasm opera/wasm.sator -o backend.wasm
```

Use `--entry NAME` before `-o` to select a function other than `compile`.
This dialect accepts `kernel def` with U32, Bool, Unit returns, Array(U32),
Mut(U32), named array arguments, buffers, calls, recursion, indexing,
assignment, if, while, for, len and scalar select. It rejects unsupported
syntax including laws, floating point, tuples and parallel operators.
A packed U32 literal such as `"st_"` denotes `0x73745f`. It holds one to
four printable ASCII bytes in display order. Quotes and backslashes are
excluded and there are no escapes. The scalar and binary64 readers do
not accept packed words.

The host uses a fresh instance per request. A vector is a byte pointer
to a little-endian word count followed by U32 elements. At pointer zero,
the input vector contains the entry byte count, entry bytes and source
bytes, one byte per word. The result vector holds Wasm bytes. An empty
result signals rejection. Array accesses check bounds. Invalid Boolean
parameters, zero divisors, exhausted heap or stack can trap. The caller
must supply valid, disjoint array storage and respect the borrowing rules.

Limits include 131072 request words, 256 functions, 64 parameters,
1024 live bindings, nesting depth 48 and output below 1 MiB. Linear memory
is 32 MiB, including 2 MiB reserved for input. Storage lasts for the
instance lifetime. Use trusted compiler images and limit execution
externally when running arbitrary programs.

The [CI check](../tools/check_self_host.py) compares all three compiler
images byte for byte, exercises synthetic programs and uses generation
three to compile the scalar writer. It gives that writer the Rust-linked
adder schedule, checks its exact output with Lean against the original
source and contract, then runs all 512 inputs. Reproducibility cannot
exclude shared bugs. This adder verdict covers the adder artifact.
Review the compiler itself separately before running it.

## Portable compiler with device writers

Run `python3 tools/package_opera.py -o OPERA.zip` with Python and Lean
4.36.0 to package the source, replayed compiler, Node host, fixed RTL
library and examples. The independent verifier stays in a separate
trusted checkout. Extract the archive and follow its README.

To build just the compiler, use the steps below. It includes the linked scalar and F64
readers, bootstrap kernel compiler, Wasm writers and all six device
writers. The following commands require Python and Lean 4.36.0.

```sh
export SATOR_LEAN="$(elan which lean)"
python3 tools/assemble_opera.py --portable -o portable.sator
python3 tools/seed.py portable.sator -o portable.wasm
```

Take `portable.wasm` and [opera.mjs](../tools/opera.mjs) to a Node host.
The `--portable` flag calls the writers inside the module. The host needs
no OPERA source tree for these commands.

```sh
node tools/opera.mjs portable.wasm examples/linked/main.sator --portable --linked -o linked.wasm
node tools/opera.mjs portable.wasm examples/linked/main.sator --portable --elf -o linked.elf
node tools/opera.mjs portable.wasm examples/checked64/tree.sator --portable --binary64 -o tree.wasm
node tools/opera.mjs portable.wasm examples/checked64/tree.sator --portable --binary64 --ptx -o tree.ptx
```

The same flags accept `--entry NAME` before `-o`. A generic host can
instead send the prefixed name directly through the vector ABI.

| Input | Wasm | Linux x86-64 ELF | PTX | Verilog |
| --- | --- | --- | --- | --- |
| Linked scalar | `scalar:main` | `elf:main` | `ptx:main` | `rtl:main` |
| F64 | `binary64:main` | `elf64:main` | `ptx64:main` | `rtl64:main` |

Bootstrap kernels retain unprefixed entries. To reproduce the compiler,
use `node tools/opera.mjs portable.wasm portable.sator -o next.wasm`.
The F64 Verilog writer produces the instruction ROM and wrapper. To use
it without adjacent files, run the first command below. Link the two
fixed hardware sources in this order before verification or simulation.
In a checkout, `--portable --binary64 --verilog` links them automatically.

```sh
node tools/opera.mjs portable.wasm examples/checked64/tree.sator --entry rtl64:main -o wrapper.v
cat wrapper.v opera/fpu64.v opera/rtl64.v > tree.v
```

Node runs a trusted compiler without checking contracts. To check the
compiler, observed inputs and outputs, and application in Lean, pass the
portable module to the existing `--unified-wasm` option.

```sh
target/debug/tenet verify examples/linked/main.sator --contract examples/linked/spec.sator \
  --unified-wasm portable.wasm --wasm linked.wasm --elf linked.elf
python3 tools/verify.py examples/checked64/tree.sator --binary64 --contract examples/checked64/spec.sator \
  --unified-wasm portable.wasm --wasm tree.wasm --ptx tree.ptx --result 33153 --arg 257 --arg 1.0000000000000002
```

For [F64 arithmetic chains and direct min/max](../research/independent-verification.md#universal-binary64-arithmetic-translations),
pass `--all-inputs` without a result or arguments. This checks
the selected device artifact and the Wasm for every pair of input bits.
Use `--all-targets ELF PTX VERILOG` with `--wasm` and `--unified-wasm`
to [check the whole set](../proof/OperaReview.lean) in one invocation.
This requires the portable profile. Lean reads the original source and
each artifact once and shares the bytes across all four checks.

The [portable proof](../proof/OperaPortable.lean) checks the device call
as well as the Wasm call. The [compact profile](#one-compiler-module-for-three-wasm-targets)
keeps only the three Wasm paths in the module and rebuilds device writers
from separate sources. Both require a reviewed checkout or embedded
reviewer. See [what remains trusted](../research/independent-verification.md#unified-device-review).

## Checked four-target builds

Start with Python, Lean 4.36.0 and a reviewed checkout. This builds
OPERA itself from SATOR and uses its translated methods to compile the
application. It requires no bootstrap binary, Node or Rust toolchain.
The output directory must be new.

```sh
export SATOR_LEAN="$(elan which lean)"
python3 tools/compile_sator.py examples/linked/main.sator --contract examples/linked/spec.sator \
  --from-source --all-targets -o build
```

After the joint verdict, `build/` contains `portable.wasm`, `app.wasm`,
`app.elf`, `app.ptx` and `app.v`. The same option supports both binary64
modes below. To reuse a [portable compiler](#portable-compiler-with-device-writers)
instead, supply its path with `--unified-wasm`. This publishes only the
four application files. The following example uses `portable.wasm` in
the current directory.

```sh
export SATOR_LEAN="$(elan which lean)"
python3 tools/compile_sator.py examples/linked/main.sator --contract examples/linked/spec.sator \
  --unified-wasm portable.wasm --all-targets -o linked
target/debug/tenet verify examples/linked/main.sator --contract examples/linked/spec.sator \
  --unified-wasm portable.wasm --wasm linked/app.wasm --all-targets linked/app.elf linked/app.ptx linked/app.v
```

Scalar laws are proved for all modeled inputs. To check one recursive
F64 invocation, provide its arguments and expected result. The second
command repeats the review without the Rust launcher.

```sh
python3 tools/compile_sator.py examples/checked64/tree.sator --binary64 --contract examples/checked64/spec.sator \
  --result 33153 --arg 257 --arg 1.0000000000000002 --unified-wasm portable.wasm --all-targets -o tree
python3 tools/verify.py examples/checked64/tree.sator --binary64 --contract examples/checked64/spec.sator \
  --result 33153 --arg 257 --arg 1.0000000000000002 --unified-wasm portable.wasm \
  --wasm tree/app.wasm --all-targets tree/app.elf tree/app.ptx tree/app.v
```

For [universal F64 arithmetic](../research/independent-verification.md#universal-binary64-arithmetic-translations)
use `--binary64 --all-inputs` without observations or arguments.
Add [`--contract spec.sator`](../research/independent-verification.md#proving-an-exact-f64-contract-for-all-inputs)
to prove exact result laws for every input pair.
For expressions such as `(x + y) * (x - y)`, you can also pass
[`--reference reference.sator`](../research/independent-verification.md#checking-against-an-independent-f64-kernel)
with `--all-targets`. TENET compares both ordered trees and checks all four outputs.
For [immutable F64 locals](../research/independent-verification.md#reusing-immutable-f64-locals),
supply an exact law or use a reference with joint review.
The [example](../examples/locals64/main.sator) reuses a difference twice
in an addition and again in a multiplication.
See the [joint guarantee and trust boundary](../research/independent-verification.md#joint-portable-review).

## One compiler module for three Wasm targets

The [SATOR driver](driver.sator) joins the bootstrap compiler, linked
scalar frontend, scalar Wasm writer and binary64 frontend in one module.
The [packager](../tools/assemble_opera.py) renames the two standalone
`compile` declarations to `kernel_wasm` and `scalar_wasm` and concatenates
the sources. Keep the assembled file for independent inspection.

```sh
export SATOR_LEAN="$(elan which lean)"
python3 tools/assemble_opera.py -o unified.sator
python3 tools/seed.py unified.sator -o unified.wasm
target/debug/tenet verify unified.sator --self-host --wasm unified.wasm
```

The first two commands require only Python and Lean. The third repeats the
self-host check through the Rust launcher. To compile on a separate machine,
take the Wasm and [Node host](../tools/opera.mjs). There is no need to
ship the readers or writers as separate files.

```sh
node tools/opera.mjs unified.wasm unified.sator -o next.wasm
node tools/opera.mjs unified.wasm examples/scan.sator --entry main -o scan.wasm
node tools/opera.mjs unified.wasm examples/linked/main.sator --entry scalar:main -o linked.wasm
node tools/opera.mjs unified.wasm examples/checked64/tree.sator --entry binary64:main -o tree.wasm
```

This host compiles without checking contracts. An unprefixed name selects
a bootstrap kernel, including `compile` for the compiler itself. The driver
removes `scalar:` or `binary64:` before looking up the application entry.
The 128-byte name and 131072-byte request limits include the prefix.

For checked Wasm output, use a reviewed checkout and `--unified-wasm`.
Give the actual application name as `--entry` (default `main`). The
launcher chooses the prefix, requires the seed to match the assembled
source and replay itself, and compares its output with the separate
pipeline. It also requires a direct application verdict before publication.

```sh
python3 tools/compile_sator.py examples/linked/main.sator --unified-wasm unified.wasm \
  --contract examples/linked/spec.sator -o checked-linked.wasm
python3 tools/compile_sator.py examples/checked64/tree.sator --binary64 --unified-wasm unified.wasm \
  --contract examples/checked64/spec.sator --arg 257 --arg 1.0000000000000002 \
  --result 33153 -o checked-tree.wasm
```

To check existing artifacts, supply the original program, the compiler
module and the application module separately. Use the unprefixed entry
name. The following commands review the earlier Node outputs.

```sh
target/debug/tenet verify examples/linked/main.sator --contract examples/linked/spec.sator \
  --unified-wasm unified.wasm --wasm linked.wasm
target/debug/tenet verify examples/checked64/tree.sator --binary64 \
  --contract examples/checked64/spec.sator --unified-wasm unified.wasm \
  --wasm tree.wasm --result 33153 -- 257 1.0000000000000002
python3 tools/verify.py examples/scan.sator --kernel --unified-wasm unified.wasm --wasm scan.wasm
```

Add [`--replay INPUT OUTPUT`](#replay-a-mutable-kernel) to the kernel
command to check one call. Both launchers support all three modes.
For binary64, Python takes one `--arg` per argument. Provide one application
source and up to 63 contract files. Mutable bootstrap kernels exclude
contracts. The unified option requires direct Wasm for review and excludes
`--compiler-wasm`, `--self-host`, tensors and evidence directories.

[OperaUnified](../proof/OperaUnified.lean) relates the decoded compilation,
the separate build and the application verdict. The reviewer reconstructs
the scalar MIR from the original program and compares every U32 word at
both the reader return and the writer call. The [transfer proof](../proof/OperaTransfers.lean)
binds these observations to the execution producing the checked bytes.
For F64 the reviewer checks the exact input to `lower64` and its Wasm return.
The compiler supplies no trace. See [scope and trust assumptions](../research/independent-verification.md#unified-wasm-review).

### Unified scalar targets

Supply the compiler, its application Wasm and one scalar target. The
Wasm and target writers receive the same linked MIR. Lean reconstructs
that MIR from the source, checks both outputs and checks the laws on
the same private snapshots. This example uses the earlier `unified.wasm`
and `linked.wasm`. The target writer sources must be available to Node.

```sh
src=examples/linked/main.sator
law=examples/linked/spec.sator
node tools/opera.mjs unified.wasm "$src" --elf -o linked.elf
target/debug/tenet verify "$src" --contract "$law" --unified-wasm unified.wasm \
  --wasm linked.wasm --elf linked.elf
python3 tools/verify.py "$src" --contract "$law" --unified-wasm unified.wasm \
  --wasm linked.wasm --elf linked.elf
```

Choose `--ptx` or `--verilog` when generating and reviewing a different target.
To build and check a new file in a reviewed checkout with Python and
Lean, run the following command.

```sh
python3 tools/compile_sator.py "$src" --contract "$law" --unified-wasm unified.wasm \
  --verilog -o linked.v
```

This command checks the application Wasm privately and publishes only
the requested Verilog. See [the four-target theorem](../proof/OperaScalarTargets.lean)
and the [scope of the device models](../research/independent-verification.md#unified-device-review).

### Unified binary64 targets

In binary64 mode the same unified compiler also builds the selected
device writer through its bootstrap kernel path. Use the Wasm from
the previous example as the intermediate for review. Choose one of
`--elf`, `--ptx` or `--verilog`. For example, generate and check a PTX
file with no Rust or Node installation.

```sh
src=examples/checked64/tree.sator
law=examples/checked64/spec.sator
python3 tools/compile_sator.py "$src" --binary64 --unified-wasm unified.wasm \
  --contract "$law" --ptx --arg 257 --arg 1.0000000000000002 --result 33153 -o tree.ptx
python3 tools/verify.py "$src" --binary64 --unified-wasm unified.wasm \
  --contract "$law" --wasm tree.wasm --ptx tree.ptx \
  --arg 257 --arg 1.0000000000000002 --result 33153
```

With the Rust launcher the corresponding review command is

```sh
target/debug/tenet verify "$src" --binary64 --unified-wasm unified.wasm \
  --contract "$law" --wasm tree.wasm --ptx tree.ptx --result 33153 -- 257 1.0000000000000002
```

Each review checks the supplied application Wasm, the regenerated
writer module and the entire supplied target file. The [cross-target
proof](../proof/OperaUnifiedTargets.lean) joins three such reviews of
the same request. It covers the reported invocation in the Lean models.
The Verilog writer emits the ROM wrapper and the launcher appends
the reviewed hardware sources. No GPU or FPGA is required for this check.

## Compiling applications directly from source

Python and Lean 4.36.0 can run the compiler's SATOR code directly. Start
from the repository root. The output file must be new.

```sh
export SATOR_LEAN="$(elan which lean)"
python3 tools/compile_sator.py examples/linked/main.sator \
  --contract examples/linked/spec.sator -o linked.wasm
python3 tools/compile_sator.py examples/checked64/tree.sator --binary64 \
  --contract examples/checked64/spec.sator --arg 257 --arg 1.0000000000000002 \
  --result 33153 -o tree.wasm
```

The [driver](../tools/compile_sator.py) snapshots one source and up to
63 separate `--contract` files, each at most 131072 bytes. The default entry
is `main`. It uses fresh Lean
workspaces for generation and verification. No Wasm seed, Node, Rust, or
compiler-supplied Lean code is needed.

* Scalar mode runs `lower_linked` from the combined compiler and scalar
  sources. [OperaPipeline.linked_sound](../proof/OperaPipeline.lean) shows
  that the entire returned U32 vector equals the encoding of the independently
  linked entry and is the input to `compile` in the selected Wasm, ELF,
  Verilog or PTX writer. This includes
  the header, type tags, label and four words per instruction. For example,
  a Bool literal and result replaced with U32 can produce identical Wasm.
  The MIR check rejects this substitution. The separate direct verdict
  establishes the scalar laws and module result for all modeled inputs.
* Binary64 mode runs `lower64` from the combined compiler and float sources.
  It emits Wasm directly. With `--elf`, `--ptx` or `--verilog`, a second SATOR
  stage reads the module and emits Linux machine code, PTX or a circuit ROM. Supply the arguments
  and expected result. The independent binary64 verifier checks the entire translation and replays
  the call and its laws for those inputs only.

`stage_sound` relates each successful stage to the typed OPERA methods
executed by the Lean machine. `build_sound` checks that no word was truncated
in conversion to bytes. [OperaApplication](../proof/OperaApplication.lean)
combines generation and the direct verdict over the same source, contract
list, entry and output bytes. The scalar proof uses the same linked method
for the MIR equality and execution theorem. The binary64 proof relates
the generated bytes, source evaluation, VM result and reported value on
the supplied arguments. Each invocation uses a fresh heap and the replay
limits below. The launcher writes the candidate only after the appropriate
direct verdict succeeds. The trust boundary includes the reviewed models,
Lean execution and kernel, Python, private files and I/O. These are checks
on individual compilations. They do not prove general compiler correctness,
termination, or the behavior of external Wasm engines.

Run `python3 tools/check_pipeline.py target/debug/opera` after building the
Rust binaries for a separate cross-check. The test introduces the Rust seed
and Node only after exercising source-only compilation with an empty PATH.

### Rebuilding the compiler stages

Use the [standalone seed](#standalone-compiler) to check that the compiler
can also regenerate every selected reader and writer. For example, build
a Linux executable and check the recursive binary64 example with its law.

```sh
python3 tools/compile_sator.py examples/checked64/tree.sator --binary64 --elf \
  --compiler-wasm compiler.wasm --contract examples/checked64/spec.sator \
  --arg 257 --arg 1.0000000000000002 --result 33153 -o checked-tree
```

Add `--compiler-wasm compiler.wasm` to scalar or binary64 builds targeting
Wasm, ELF, PTX or Verilog. Lean checks the seed against `compiler.sator`,
runs it on itself, then uses the same seed to build every required stage.
It checks the full Wasm of each stage and decodes its instructions.
[OperaRebuild](../proof/OperaRebuild.lean) proves that these methods give
the same execution as the reviewed stage sources for this compilation.
Scalar readers pass the full MIR to the writer. Binary64 readers produce
Wasm directly, with one further stage for other targets. The binary64
Verilog writer produces only the ROM. The independently checked hardware
files are appended separately.

The compiler seed is optional. With or without it, the launcher requires
a separate TENET verdict on the application before writing the output.
The rebuild check covers this set of compiler inputs. Only the application
verdict checks the application's contracts.

## Linux x86-64 executables

[linux.sator](linux.sator) writes a complete static ELF from the same
linked scalar MIR as the Wasm writer. It emits stack-based x86-64 code,
entry and argument checks, decimal output and exit, without an assembler
or linker. Build a checked executable with Lean and Python.

```sh
export SATOR_LEAN="$(elan which lean)"
python3 tools/compile_sator.py examples/adder/ripple.sator --elf --entry ripple \
  --contract examples/adder/spec.sator -o adder
```

On Linux x86-64, `./adder 15 15 1` prints `31`. The checked launcher sets
owner-only executable permissions on POSIX. Each argument is an unsigned
decimal U32. Bool accepts only 0 and 1. Invalid arguments exit with code 2.
Use a new output path. The target accepts the linked scalar subset, with
at most 127 parameters and 1008 total parameter and instruction slots.
For binary64, use [Linux ELF](#binary64-linux-x86-64), Wasm, [PTX](#binary64-ptx) or [Verilog](#binary64-verilog).

The Node route requires an existing seed and produces an unchecked file.
Review it before granting execute permission. The separate TENET and Python
commands below perform the same review.

```sh
node tools/opera.mjs compiler.wasm examples/adder/ripple.sator --elf --entry ripple -o adder.elf
python3 tools/verify.py examples/adder/ripple.sator --entry ripple --contract examples/adder/spec.sator --elf adder.elf
target/debug/tenet verify examples/adder/ripple.sator --entry ripple --contract examples/adder/spec.sator --elf adder.elf
```

[linux_application](../proof/OperaApplication.lean) connects the two
SATOR stages and their shared MIR to the Linux verdict. The [capacity
proof](../proof/OperaLinux.lean) bounds the canonical image by the
writer's reservation, including the cursor. A select with its store takes
30 bytes. The allocation uses at most 37898 U32 words. These bounds apply
to the accepted encoding. See [the trust boundary](../research/independent-verification.md#checking-a-standalone-linux-executable)
for the assumptions about execution.

Run `python3 tools/check_elf.py target/debug/tenet` on Linux x86-64 after
building the Rust binaries. On other hosts, supply `--linux-container IMAGE`
with a local Python 3 image capable of running x86-64 binaries. The test
compares OPERA executed by Lean and Node with Rust's unoptimized stack
output. It exercises both reviewed backends on 512 synthetic adder inputs,
checks unsigned boundaries and malformed invocations, and rejects altered
images and malformed MIR. A synthetic writer that swaps the add and
subtract opcodes must fail review without publishing a file.

## Standalone Verilog and PTX

[verilog.sator](verilog.sator) emits combinational wires and assignments.
[ptx.sator](ptx.sator) emits a PTX 7.0 batch kernel for sm_70. It fuses
adjacent multiply/add and comparison/select pairs where applicable,
slices the program backwards from its result and checks Boolean rows in
groups of four, including unused Booleans. Both use [text.sator](text.sator)
to check MIR shape, identifiers, slot types, operand order and padding.
The writers accept at most 128 ASCII name bytes, 127 arguments and 1008
slots including parameters. The linked reader currently limits each
declaration to 64 arguments. These targets accept the linked integer and
Boolean subset. For F64 use [binary64 PTX](#binary64-ptx) or
[binary64 Verilog](#binary64-verilog).

To build with Python and Lean alone, choose new output paths.

```sh
export SATOR_LEAN="$(elan which lean)"
python3 tools/compile_sator.py examples/adder/ripple.sator --entry ripple \
  --contract examples/adder/spec.sator --verilog -o adder.v
python3 tools/compile_sator.py examples/adder/ripple.sator --entry ripple \
  --contract examples/adder/spec.sator --ptx -o adder.ptx
```

With a Wasm seed, Node can also emit unchecked candidates. Check them
against the original files before use. The Python and Rust launchers
support both targets.

```sh
node tools/opera.mjs compiler.wasm examples/adder/ripple.sator --verilog --entry ripple -o candidate.v
node tools/opera.mjs compiler.wasm examples/adder/ripple.sator --ptx --entry ripple -o candidate.ptx
python3 tools/verify.py examples/adder/ripple.sator --entry ripple --contract examples/adder/spec.sator --verilog candidate.v
target/debug/tenet verify examples/adder/ripple.sator --entry ripple --contract examples/adder/spec.sator --ptx candidate.ptx
```

[Device verification](../research/independent-verification.md#checking-standalone-verilog-and-ptx)
covers exact source text for the target and its modeled behavior before
assembly or synthesis. Run `python3 tools/check_devices.py target/debug/tenet`
to compare the three routes, simulate RTL and synthesized iCE40 cells,
and check synthetic altered or unrelated programs. For synthetic raw MIR
limits, run `node tools/check_device_mir.mjs compiler.wasm`.

## Independent bootstrap review

```sh
python3 tools/verify.py opera/compiler.sator --self-host --wasm compiler.wasm
python3 tools/verify.py opera/wasm.sator --kernel --entry compile --wasm backend.wasm
cargo build --locked --bins
target/debug/tenet verify opera/compiler.sator --self-host --wasm second.wasm
python3 tools/check_lean_seed.py target/debug/opera
python3 tools/check_self_host.py target/debug/tenet
python3 tools/check_kernel_host.py target/debug/tenet
python3 tools/check_replay.py target/debug/tenet
```

The reviewer reads the original sources in command-line order, joined by
one LF as in the Node driver. For the scalar reader use `opera/compiler.sator
opera/scalar.sator --entry lower`. For the binary64 reader use
`opera/compiler.sator opera/float.sator --entry lower64`. These readers
themselves use integer kernels. Use the separate modes below for their outputs.

[KernelSource](../proof/KernelSource.lean) reconstructs function signatures,
local scopes, argument loans and typed operations, including unreachable
functions. It rejects unsupported syntax and uses a 100000-token limit.
[KernelWasm.check_sound](../proof/KernelWasm.lean) links each source
declaration to its independently lowered method in order, checks the entry
index and requires exact equality of the whole Wasm file, including both
runtime routines, the heap layout and exports. The printed number counts
source functions. Use [binary frames](#replay-a-mutable-kernel) for a
concrete invocation. This mode rejects contracts, `--result`, evidence
directories and `--binary64`.

`--self-host` adds a fixed point check for one compiler source with a
`compile(Array(U32)): Array(U32)` entry. After full image comparison,
[KernelDecode](../proof/KernelDecode.lean) recovers locals and operations
from all Wasm bodies, taking the function signatures and instruction
counts from the independent source reader. The decoder checks the exact
runtime routines. It operates only on this canonical encoding.
[KernelMachine](../proof/KernelMachine.lean) executes the decoded methods
on the UTF-8 bytes of the entry and source. [replay_sound](../proof/KernelReplay.lean)
requires the ordinary translation verdict, equality of decoded and
reconstructed methods, and byte-for-byte reproduction of the supplied
module. Limits include 4096 instructions per method, 512 suspended calls
and 64 million interpreter steps. Traps and budget exhaustion reject.

`opera bootstrap --verified opera/compiler.sator -o compiler.wasm`
runs the embedded seed implementation and requires this self-hosting
verdict against the independently supplied source before writing the destination. The
supplied file is read as data. Omitting it in verified mode or changing
a helper so its translation differs leaves the output absent. The
unverified form is `opera bootstrap -o compiler.wasm`. To check a
producer you do not trust, use a separate reviewed checkout with the
Python command above. The integrated command trusts its own launcher,
embedded Lean model, staging directory and final write.

For translation identity, trust the reviewed Lean source and kernel,
Lean execution, launcher and file I/O. Only `--self-host`, `--compiler-wasm`
and `--replay` request execution of decoded operations in Lean. The reviewer never loads
compiler-supplied Lean code or invokes a host Wasm engine. The seed compiler
and Rust toolchain need not be trusted for byte identity.

[KernelStore](../proof/KernelStore.lean) relates the interpreter's dense
word array to the runtime memory model for initialization, successful
reads, writes and allocation, capacity failure and checked indexing.
[KernelHeap](../proof/KernelHeap.lean) models the allocation bytes through
the heap cursor update. Given a valid cursor and writable heap words,
insufficient capacity traps. Otherwise the length word is stored, other
words are preserved at this point, and the cursor advances by exactly
four bytes per element plus the length word without wrapping. The
subsequent loop is proved by induction in [KernelFill](../proof/KernelFill.lean).
`vector_spec` connects reservation, initialization and reads. Every valid
index returns the requested word, every other index traps, the length
is preserved and unrelated words are unchanged. The zero-fill fast path
assumes the new cells were zero, as in fresh Wasm memory with a bump
allocator. The model assumes aligned, writable word storage and uses
the fixed block structure and instruction subset of these helpers.

[KernelAllocations](../proof/KernelAllocations.lean) extends this result
to finite sequences of calls with no intervening stores. Given an aligned
cursor and a zeroed free region, `sequence_ok` proves that every checked
read of every earlier vector still sees its original fill value in bounds
and traps out of bounds. The remaining free region stays zeroed.
`sequence_overflow` proves failure when the total including length words
exceeds capacity. It makes no rollback claim about earlier allocations.

[KernelLinear](../proof/KernelLinear.lean) covers interleaved stores,
allocations and calls for any finite step budget. The executable replay
keeps a dense array. The second semantics uses a heap cursor and aligned
32-bit words addressed by byte offsets. It runs the encoded address,
reservation and fill routines. Starting with matching valid memories,
`step` preserves correspondence after each instruction and `run_eq`
preserves rejection or the returned stack, cursor, all aligned words
in the 32 MiB memory and the recorded transfers. Both models reject
direct accesses outside the allocated prefix. Failure does not identify
the cause or give a final state.

For successful runs, [full_run](../proof/KernelLinearBounds.lean) also
allows direct accesses to use the full memory bound without consulting
the heap cursor. This implication goes one way. A read of the first free
word can succeed in the larger model and fail replay. Alignment is still
required. The abstraction does not describe arbitrary byte accesses.

[KernelLinearABI](../proof/KernelLinearABI.lean) connects these results
to the vector ABI. `linear_replay` covers the compiler's own bytes,
`Generates.linear` covers both compiler and application bytes,
`Observed.linear` includes stage inputs and results, and
`Invocation.linear_sound` covers the return and mutable regions.
[KernelLinearBytes](../proof/KernelLinearBytes.lean) projects each aligned
word to four little-endian bytes. It proves readback and preservation of
every byte outside a store. For an accepted mutable replay,
`accepted_bytes` gives a full-bound run of the decoded program, the same
final bytes throughout memory and the exact serialized result file.
The proof lets TENET run the dense interpreter once. Both semantics
share the decoded control flow, arithmetic, fuel, ABI and observation
policy. This comparison cannot detect a defect common to those definitions.

The [engine test](../tools/check_kernel_memory.mjs) reads every element
of synthetic vectors including exact-capacity allocations and checks
overflow traps. It also checks vectors across stores and later allocations.
[KernelLinearCases](../proof/KernelLinearCases.lean) checks exact step limits,
bad accesses and preservation of an earlier snapshot after a later write.
[KernelAddress](../proof/KernelAddress.lean)
executes the encoded address helper in a small Lean machine. For an
in-bounds vector and a readable length word, it proves the exact byte
address for every valid index and a trap for every out-of-range index.
There is no general proof of the mutable
kernel translation's execution semantics, of termination, or of the
compiler algorithm for arbitrary inputs. Running the module still relies
on the host ABI, memory invariants and Wasm engine. Review each output
against its own original program and contracts.

## Replay a mutable kernel

The [prefix sum](../examples/scan.sator) reads an array, writes the running
totals into a second array and returns the total. The synthetic input below
contains `[2,3,5]` and a buffer with three zeros. Expect the return value
10 followed by the final buffer `[2,5,10]`. Each vector starts with its length.

```sh
export SATOR_LEAN="$(elan which lean)"
python3 - <<'PY'
import struct
with open("scan.in", "xb") as f:
    f.write(struct.pack("<8I", 3,2,3,5, 3,0,0,0))
with open("scan.out", "xb") as f:
    f.write(struct.pack("<5I", 10, 3,2,5,10))
PY
python3 tools/compile_sator.py examples/scan.sator --kernel --replay scan.in scan.out -o scan.wasm
```

This runs [OPERA](compiler.sator) in Lean and publishes only after an
independent kernel verdict. No Rust, Node or prebuilt compiler is needed.
Review the files separately with a [seed](#standalone-compiler) as follows.

```sh
target/debug/tenet verify examples/scan.sator --kernel --wasm scan.wasm --compiler-wasm compiler.wasm --replay scan.in scan.out
python3 tools/verify.py examples/scan.sator --kernel --wasm scan.wasm --compiler-wasm compiler.wasm --replay scan.in scan.out
```

Both optional checks also apply to `tools/compile_sator.py --kernel`.

* `--compiler-wasm FILE` verifies OPERA against the reviewer's own
  `opera/compiler.sator`, requires a byte-identical self-compilation and
  runs that same decoded compiler on the selected entry and original
  kernel source. Its output must equal the supplied module. This establishes
  reproducibility. It cannot establish who originally wrote a file.
* `--replay INPUT OUTPUT` checks one modeled call. Both files hold unsigned
  little-endian 32-bit words without a global header. Supply parameters
  in declaration order. Encode U32 as one word, Bool as a single 0 or 1,
  and Array or Mut as a count followed by that many words. Output starts
  with the return value using the same encoding. Unit contributes no words.
  Append all final Mut vectors in declaration order, each with its count,
  even when no element changed.

Omit both flags to check just the entire translation. A failed call, invalid
Boolean, malformed length, extra data, unsupported type, bounds error or
exhausted replay budget rejects the replay. See [proofs and limits](../research/independent-verification.md#mutable-bootstrap-kernels).
Run `python3 tools/check_kernel_invocation.py target/debug/tenet` for the
synthetic execution and compiler fault cases.

## Standalone scalar translation

With the standalone compiler above, `--scalar` compiles the [scalar
reader](scalar.sator) and [writer](wasm.sator) in memory. The reader
shares the kernel tokenizer and symbol table. It parses the original
file, checks all definitions, and lowers the selected entry to a vector
of typed MIR records. The driver passes the vector unchanged to the
writer. Neither stage invokes Rust. Keep the three SATOR sources next
to the driver in the repository layout.

```sh
node tools/opera.mjs compiler.wasm examples/adder/ripple.sator --scalar --entry ripple -o ripple-direct.wasm
python3 tools/verify.py examples/adder/ripple.sator --entry ripple --contract examples/adder/spec.sator --wasm ripple-direct.wasm
target/debug/tenet verify examples/adder/ripple.sator --entry ripple --contract examples/adder/spec.sator --wasm ripple-direct.wasm
python3 tools/check_scalar_host.py target/debug/tenet
```

This path supports pure `def` with U1 through U32, Bool, decimal
constants, immutable bindings, casts, literal shifts, comparisons,
arithmetic, bit operations and nested conditionals. It has no optimizer.
It rejects calls, embedded laws, non-scalar types and reserved kernel
identifiers. Use separate contracts for review. The instruction limit
including parameters is 50000. The full evidence verifier has a smaller
limit of 1008 slots and requires `--no-opt` on the evidence producer
to reproduce the direct schedule reliably.

The standalone reviewer takes the original source, original contract and
published module. [direct_sound](../proof/Verdict.lean) connects successful
source reconstruction, type checks, exact Wasm bytes and replay of the
laws to the modeled result on every typed input. The Python launcher
and Lean checker run without Rust. A direct verdict concerns only that
scalar translation. It does not certify the compiler binary or Node.

The [test](../tools/check_scalar_host.py) translates the adder and both OPERA
comparison rules and reviews them before asking Rust for any evidence. It compares every
record and byte, submits the translations to Lean, swaps valid modules
between programs, and checks execution. The [external image
theorem](../proof/Verdict.lean) connects a separately supplied Wasm
file to execution of the original scalar body on typed inputs. The
test also exercises synthetic width, shift and rejection cases.

### Calls between scalar functions

Use `--linked` for a pure scalar file with nonrecursive calls. The
[linker](scalar.sator) collects declarations before parsing bodies,
isolates the callee's local scope and expands calls into the same
four-word MIR used by the scalar writer. Its memo table uses the
function and actual MIR argument IDs, including zero-argument calls.
It checks unused functions as well. The original `--scalar` mode
continues to reject calls.

```sh
node tools/opera.mjs compiler.wasm examples/linked/main.sator --linked -o linked.wasm
python3 tools/verify.py examples/linked/main.sator --contract examples/linked/spec.sator --wasm linked.wasm
python3 tools/check_linked.py target/debug/tenet
```

The [synthetic example](../examples/linked/main.sator) calls a later
definition twice with the same argument. The test checks the 512 possible
input tuples, compares the exact output with Rust without optimization
and asks Lean to reject a change in the callee. The reader itself can
be reviewed with `--kernel --entry lower_linked` and the same two
source files as `lower`. Expression and call nesting share the depth
limit of 48. Each root permits 4096 call sites after expansion,
66000 memo words and 4096 emitted instructions. A cycle, an unknown
function, a type mismatch or a limit violation rejects translation.
The scalar verdict proves the reconstructed linked result and laws
for the specific module. The general linker algorithm is unproved.

## Standalone binary64 translation

`--binary64` compiles the [binary64 frontend and writer](float.sator)
with the standalone compiler, then translates a kernel file to Wasm.
Use the same fresh `compiler.wasm` as above.

```sh
node tools/opera.mjs compiler.wasm examples/checked64/tree.sator --binary64 -o tree.wasm
python3 tools/verify.py examples/checked64/tree.sator --binary64 --contract examples/checked64/spec.sator --wasm tree.wasm --result 33153 --arg 257 --arg 1.0000000000000002
target/debug/tenet verify examples/checked64/tree.sator --binary64 --contract examples/checked64/spec.sator --wasm tree.wasm --result 33153 -- 257 1.0000000000000002
python3 tools/check_float_host.py target/debug/tenet
```

The subset has U32, Bool and F64 parameters and returns, calls, recursion,
immutable local bindings, terminal if/else, lazy Boolean operators and
select, arithmetic, comparisons, conversions, sqrt, abs, min, max and
two-word bit operations. Use `1.0f64`, `1.0_f64` or `F64(1.0)` for a literal.
The last form reads the decimal directly at binary64 precision and permits
a leading minus, including `F64(-0.0)`. A fraction without a suffix must be
the sole argument of `F64`. For example, write `F64(1.0) + x` instead of
`F64(1.0 + x)`. The reader requires digits on both sides of the point,
at most 1200 characters including the point, and lowercase suffixes
when present. It rejects overflow, floating
remainder, integer negation, loops, arrays and mutable locals.

Both operands of `<<` and `>>` must be U32. The count wraps modulo 32,
and right shift fills with zeros. Addition and subtraction bind more tightly
than shifts. [Word rotation](../examples/shifts64/main.sator) mixes the low
and high words of an F64. Its [contract](../examples/shifts64/spec.sator)
masks the counts explicitly. Check one invocation from source with

```sh
python3 tools/compile_sator.py examples/shifts64/main.sator --binary64 \
  --contract examples/shifts64/spec.sator --result 1072693250 \
  --arg 1.0000000000000002 --arg 33 --all-targets --from-source -o shifts64
```

The decimal converter uses U32 operations to extract powers of two,
including a guard bit and the remaining nonzero tail for ties to even.
Returns and bit observations publish a canonical NaN. Min and max
preserve the first of two equal zeros. The [test](../tools/check_float_host.py)
compares a synthetic 170-literal module with the Rust emitter and checks
the constant bits against Python. It also sends the actual SATOR-produced
Wasm, source, contract and observations through the binary64 Lean reviewer.
The standalone reviewer reconstructs the kernel tree directly from the
source. It decodes the supplied Wasm and checks its modeled execution
against the source result and the reported observation on the given inputs.
Use `--evidence DIR` as well to check the Rust text and serialized tree.
The verdict above covers the specified invocation. The [decimal proof](../research/independent-verification.md#binary64-decimal-literals)
covers digit arithmetic and rounding. The compiler's scratch arrays,
early termination and real engine execution remain outside that proof.
Run `python3 tools/check_decimal64.py target/debug/tenet` on Linux x86-64
with Node and Icarus Verilog. Other hosts can supply
`--linux-container python:3.12-slim` with a local image and x86-64 support.

### Binary64 Linux x86-64

Build and review a static Linux executable from SATOR sources with Python
and Lean 4.36.0. The [writer](elf64.sator) emits integer and SSE2 code
without Rust, an assembler, a linker or a Wasm runtime in the output.

```sh
export SATOR_LEAN="$(elan which lean)"
src=examples/checked64/tree.sator
law=examples/checked64/spec.sator
python3 tools/compile_sator.py "$src" --binary64 --elf --contract "$law" --arg 257 --arg 1.0000000000000002 --result 33153 -o tree
target/debug/tenet verify "$src" --binary64 --elf tree --contract "$law" --result 33153 -- 257 1.0000000000000002
```

The reviewer takes ordinary numeric values. The executable takes and
prints **unsigned decimal bit patterns**. A U32 occupies the low 32 bits
and a Bool is 0 or 1. An F64 occupies all 64 bits. For example, on Linux
x86-64, run the checked program with the bit pattern of 1.0000000000000002.

```sh
./tree 257 4607182418800017409
# 4674789327207661568
python3 -c 'import struct,sys; print(struct.unpack("<d", int(sys.argv[1]).to_bytes(8, "little"))[0])' "$(./tree 257 4607182418800017409)"
# 33153.0
```

Invalid arguments and modeled traps exit with status 2. The executable
does not enforce contracts at runtime. Review each new invocation separately.
With a seed, `node tools/opera.mjs compiler.wasm "$src" --binary64 --elf -o candidate`
produces an unchecked file. Pass it to the same verifier before granting
execute permission. Supply `--wasm tree.wasm` to check the intermediate too.

See [the proof and limits](../research/independent-verification.md#checking-binary64-linux-executables).
Run `python3 tools/check_elf64.py target/debug/tenet` on Linux x86-64.
On other hosts add `--linux-container python:3.12-slim` with a local image
and x86-64 execution support.

### Binary64 PTX

The [SATOR writer](ptx64.sator) reads the closed module above and emits
PTX 7.0 for sm_70. It maps operand stack slots to registers and preserves
branches and recursive device calls. Each active thread evaluates one
independent input. Recursive calls within that thread remain sequential.

Build from source with Python and Lean. The launcher checks both artifacts
before publishing `tree.ptx`. Use a fresh output path.

```sh
src=examples/checked64/tree.sator
law=examples/checked64/spec.sator
python3 tools/compile_sator.py "$src" --binary64 --ptx --contract "$law" --arg 257 --arg 1.0000000000000002 --result 33153 -o tree.ptx
target/debug/tenet verify "$src" --binary64 --ptx tree.ptx --contract "$law" --result 33153 -- 257 1.0000000000000002
```

Alternatively generate an unchecked candidate with the standalone compiler
and compare it with the Wasm file from the preceding section.

```sh
node tools/opera.mjs compiler.wasm "$src" --binary64 --ptx -o candidate.ptx
python3 tools/verify.py "$src" --binary64 --ptx candidate.ptx --wasm tree.wasm --contract "$law" --arg 257 --arg 1.0000000000000002 --result 33153
python3 tools/check_ptx64.py target/debug/tenet
```

Without `--wasm` the reviewer reconstructs the intermediate internally.
This direct check excludes `--evidence`. The [verification notes](../research/independent-verification.md#checking-binary64-ptx)
describe the batch layout, resource limits and gap between modeled execution
and a physical GPU.

### Binary64 Verilog

Use `--binary64 --verilog` to build a sequential circuit for a pure kernel.
The [SATOR writer](rtl64.sator) generates the instruction ROM and interface
from the closed Wasm module. The launcher appends the [stack machine](rtl64.v)
and [arithmetic unit](fpu64.v) from the reviewed checkout. The resulting
Verilog file is self-contained.

```sh
src=examples/checked64/tree.sator
law=examples/checked64/spec.sator
python3 tools/compile_sator.py "$src" --binary64 --verilog --contract "$law" --arg 257 --arg 1.0000000000000002 --result 33153 -o tree.v
target/debug/tenet verify "$src" --binary64 --verilog tree.v --contract "$law" --result 33153 -- 257 1.0000000000000002
python3 tools/check_rtl64.py target/debug/tenet
```

For a separate producer, run `node tools/opera.mjs compiler.wasm "$src" --binary64 --verilog -o candidate.v`.
Review the resulting file with the same TENET command. Add `--wasm tree.wasm`
to check an externally supplied intermediate. Checked publication requires the selected
binary64 input to finish within the modeled limits. See [the guarantees and trust boundary](../research/independent-verification.md#checking-binary64-verilog).

**Interface.** Drive synchronous `reset` high for one rising edge, then pulse
`start` for one cycle when idle. Keep the input vector stable until `done`.
Combinationally drive `arg` with the 64-bit cell selected by `arg_index`
(0 for unused indices). Input cells contain binary64 bits, zero-extended
U32 or Bool. Sample `result` when `done` is high and `trap` is low. A trap
also pulses `done` and invalidates the result. The example uses
`64'd257` at index 0 and `64'h3ff0000000000001` at index 1. It produces
`64'h40e0302000000000` (33153).

## Scalar Wasm backend

[wasm.sator](wasm.sator) writes the complete binary module used in a
certified scalar Wasm build. It chooses instructions and local indices,
encodes signed constants and unsigned lengths, inserts Bool guards and
constructs the type, function, export and code sections. It consumes
linked MIR for one U32 or Bool function. The separate F64 kernel backend
uses a different representation.

```sh
cargo build --locked --bins
target/debug/sator build examples/adder/ripple.sator --entry ripple --target wasm --verified --contract examples/adder/spec.sator -o ripple.wasm
python3 tools/check_wasm_bootstrap.py target/debug/tenet
python3 tools/check_compiler_wasm.py target/debug/tenet
```

The [host](../src/cli/opera/bootstrap.rs) validates operand types and
references, then serializes little-endian U32 words. Five header words
give name length, arity, instruction count, result ID and result type. Name bytes and
parameter tags follow, one per word. Every instruction has a tag and
three payload words. The tags 0, 1 and 2 represent word, Bool and select.
The remaining tags denote MIR operators. The [Cargo build script](../src/bootstrap.rs)
translates only the bundled SATOR compiler with the kernel frontend.
The resulting module accepts the MIR as data in memory. Certified scalar
Wasm builds still compare every output byte with the checked reference.

The SATOR loop independently infers the type of every destination while
emitting. It rejects forward references, mixed operands, arithmetic or
ordering on Bool, non-Boolean guards, mismatched branches and an incorrect
declared result type. Bit operations and equality support both types.
[OperaTypes.same_check](../proof/OperaTypes.lean) proves equivalence between
the numeric tag model and `Core.check` on linked instructions.
`writer_sound` applies `check_sound` to the accepted type table and
establishes a well-typed result for every valid input. The [capacity
proof](../proof/OperaBuffers.lean) bounds the body by the allocated
`16 + 11 * parameter_count + 17 * instruction_count` bytes and proves the
capacity fits in U32. This is a size bound on the functional model.

The output must equal every byte of the Rust reference module checked
by the translation certificate. A compilation failure, malformed output
or mismatch stops the build before the output file is created. With
`--verified`, Lean also checks the original program and contract. The
[CI test](../tools/check_wasm_bootstrap.py) takes the published module,
submits it to the standalone reviewer and exercises all 512 input rows
of the example in Node.

[OperaWasm.stage_correct](../proof/OperaWasm.lean) proves that the functional
model of the writer produces the same complete image as the scalar Wasm
specification and that decoding and running it yields the checked schedule's
result or rejects invalid Bool inputs. The signed LEB128 proof covers all
32-bit patterns. The model starts with typed MIR and uses the existing
unsigned encoder. It abstracts away mutable buffers, the serialization
bridge and the compilation of the writer itself. The equality check protects
each published translation against a faulty writer. The production scalar parser, linker,
optimizer infrastructure and bootstrap host still need Rust. The standalone
compiler rebuilds only the subset described above.

## Compiling part of the compiler

[check_compiler_wasm.py](../tools/check_compiler_wasm.py) builds both
comparison functions below using the SATOR writer. It supplies the
published modules, original sources, contracts and exact Rust host module
to the independent bootstrap reviewer. Only after the review succeeds
does it run both Wasm exports in Node and both Rust functions from the
checked-in module. It compares the decisions with each other and with
an independent calculation on 10,000 synthetic tuples of boundary words.

## Comparison rules

[comparison.sator](comparison.sator) implements two decisions used in the scalar [optimizer](../src/mir/fuse.rs).

* `decide_lt` classifies a strict comparison between two inclusive unsigned intervals. An answer of 0 or 1 fixes the result. An answer of 2 keeps the comparison in the program. Swapping operands and complementing known results handles the other three ordered comparisons.
* `disjoint` detects incompatible required and possible bit masks. If a required bit cannot occur in the other operand, equality is impossible. A negative answer leaves the comparison in place.

The separate [contract](comparison_contract.sator) quantifies over all 32-bit inputs and bounds. Its premises require that the inputs satisfy the supplied intervals or masks. TENET checks both decisions and the preservation of the laws through fusion. The caller supplies the bounds.

## Reproduce the generated module

With Lean 4.36.0 and Cargo, run these commands from the repository root.

```sh
cargo run --locked --example bootstrap
cargo test --locked --test bootstrap
cargo build --locked --bin tenet
python3 tools/check_bootstrap.py target/debug/tenet
```

OPERA reads the SATOR implementation and contract, verifies them with TENET, optimizes the two methods using the current compiler and compares the resulting Rust source to [the module it compiled with](../src/mir/comparison.rs). The tests also compare 10,000 input tuples with the unoptimized net evaluator. To update the generated module after changing the SATOR source, run the following commands and inspect the diff.

```sh
cargo run --locked --example bootstrap -- --write
cargo run --locked --example bootstrap
git diff -- src/mir/comparison.rs
```

## Independent check

The [bootstrap check](../tools/check_bootstrap.py) asks the compiler for two data bundles. The separate [Lean driver](../verifier/Main.lean) reads the original source and contract once, checks both bundles against them, and replays their proofs. It also regenerates the exact UTF-8 contents of the compiled-in Rust module from a restricted syntax of bindings, literals, comparisons, bit operations and branches. Any extra syntax, changed byte or unsupported instruction causes rejection. Tests exchange the entries, change two operators and inject a statement into temporary copies.

[Bootstrap.module_sound](../proof/Bootstrap.lean) proves that acceptance gives a pair of blocks whose printed text matches the file and whose modeled results on typed inputs agree with both source functions. It carries the source laws through the independent verdict. The module check uses fixed function signatures and law names. The reviewer must choose the intended contract and check that the caller supplies sound bounds.

The comparison proof assumes the meaning of the printed Rust subset, the independent source reader and the verifier's trust boundary. Rust compilation, actual machine execution and the optimizer's surrounding control flow remain outside the proof.
