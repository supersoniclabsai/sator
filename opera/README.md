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
```

OPERA reads the SATOR implementation and contract, verifies them with TENET, optimizes the two methods using the current compiler and compares the resulting Rust source to [the module it compiled with](../src/mir/comparison.rs). The tests also compare 10,000 input tuples with the unoptimized net evaluator. To update the generated module after changing the SATOR source, run the following commands and inspect the diff.

```sh
cargo run --locked --example bootstrap -- --write
cargo run --locked --example bootstrap
git diff -- src/mir/comparison.rs
```

This is a self-compiling part of OPERA. Building the complete compiler still requires Rust. The frontend, [Rust printer](../tools/bootstrap/codegen.rs), generated machine code and the optimizer's surrounding control flow are outside the two law proofs.
