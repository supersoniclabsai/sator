# Compiling OPERA's comparison rules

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

Only these two OPERA decisions are compiled from SATOR here. The proof assumes the meaning of the printed Rust subset, the independent source reader and the verifier's trust boundary. Rust compilation, actual machine execution and the optimizer's surrounding control flow remain outside the proof.
