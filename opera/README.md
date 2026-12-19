# Compiling OPERA with SATOR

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
The remaining tags denote MIR operators. Only the embedded SATOR source
is compiled with OPERA's kernel frontend and host `rustc` (or
`SATOR_RUSTC`). User MIR travels in a separate file as data. This adds
a host compilation to certified scalar Wasm builds. Ordinary uncertified
scalar builds still use the Rust emitter directly.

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
each published translation against a faulty writer. The parser, linker,
optimizer infrastructure and bootstrap host still need Rust. OPERA cannot
yet rebuild itself from SATOR alone.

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
