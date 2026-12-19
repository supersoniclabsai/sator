# Kernel checking of finite scalar laws

A narrow source type has unsigned 32-bit storage. The frontend inserts an AND with the low-bit mask at entry. Fusion can turn a later AND into a direct read with a smaller or nonconsecutive mask. A source declaration alone is therefore insufficient to select the domain of the proof. Both call-free MIR bodies carry the relevant evidence.

The baseline test used two four-bit inputs and a one-bit carry, with a ripple implementation and a five-bit arithmetic specification. The two schedules had 153 and 86 instructions. Expanding every store, selection and bit-vector operation before general proof search reached a 50-second test limit. This observation gives no verdict about that law. The largest useful input in that case has nine logical bits, so 512 rows suffice if every raw input is covered.

## Coverage

Inspect every raw parameter use in both schedules. A word must enter through a bitwise AND with a known literal. For each parameter choose a low-bit mask large enough for all those literals. Given an arbitrary raw word x, its representative is x AND that mask. Its natural value is at most the mask, giving a member of the corresponding finite domain. For every literal m used at this boundary, the kernel checks that the domain mask AND m equals m. Associativity of AND then gives equality of the original and representative reads. Canonical Bool parameters have representatives in a two-element domain. This proof uses the existing Boolean ABI hypothesis. An unused word can be represented by zero. Unrestricted raw reads and oversized products of domain sizes take the symbolic path.

## Connection to execution

Generate a compact straight-line expression with one binding per gate for each schedule. Abstract the reads at the boundary described above. Require equality of the expression on the actual raw reads with the existing interpreter result for arbitrary environments. Check the types and Boolean outputs of both schedules in the Lean kernel. For every projected tuple, require both the source law and preservation by fusion. A lemma for nested finite tests supplies the tuple corresponding to any given raw environment. The two original obligations then follow on that environment. The interpreter, type checker, coverage equations, and enumeration are all checked inside Lean. A wrong dependency, mask, expression or guessed domain must fail one of the checks.

Use the kernel reduction mode of [Lean's decision procedure](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/) and keep the dependency audit on generated theorems. No native evaluator or external SAT verdict enters the trusted path. The [Lean bit-vector implementation](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/BitVec/Basic.lean) supplies finite unsigned words and normalization to natural numbers. Existing [scalar semantics](../proof/Core.lean), [law semantics](../proof/Laws.lean), and [width results](../proof/Widths.lean) determine the obligations.

## Register reads in Boolean laws

A service rejection law with one Boolean parameter produced 71 instructions in the source schedule. The optimized schedule returned true directly. The two rows and both type checks reduced successfully under Lean 4.36.0. Reflexivity alone failed to link the source schedule to its compact circuit, even when the recursion limit was raised from 4,096 to 16,384 in a separate diagnostic run. A failure to close that equality leaves the law unproved.

Use reflexivity first. On failure, expand the [interpreter](../proof/Core.lean) and normalize a read after a write. At register `i`, writing `v` to register `j` yields `v` when `i == j` and the previous register value otherwise. Prove this rule once for arbitrary registers, words and environments. Instruction positions and operand indices in emitted schedules are concrete natural numbers. Addition, Boolean equality on these indices and selection of the resulting branch suffice to expose the same gate expressions on each side. Keep word operators and data-dependent selects intact. Any remaining mismatch must fail the equality proof.

Use the same bounded procedure for the compiler's proof script and the [independent replay driver](../proof/ScalarReplay.lean). The rule introduces no premise on caller data. In particular the equality still quantifies over every raw environment before any Boolean input is assumed valid. Leave input projection, typing, finite coverage, enumeration limits and the final dependency audit unchanged. Check the original guard, a false rejection at the allowed load limit, a three-Boolean surcharge and an independently modified circuit. The surcharge mutation changes only the final one of eight input rows.

## Limits and tests

The implementation selects a finite table for one to nine parameters with one to nine total observed bits. Each Bool counts as one. A nonzero mask contributes the position of its highest set bit plus one. The table has at most 512 rows. The existing limit of 512 slots for arguments and both instruction lists combined still applies. The symbolic path remains available for unrestricted word proofs. A proof that exceeds a resource limit remains unresolved.

Run `cargo test --test truth_tables` for all 512 projected inputs of a carry chain, noncanonical high bits, coverage checks and a concrete faulty carry. With Lean 4.36.0 installed, run `cargo test --test truth_tables -- --include-ignored` for the additional kernel checks. These cover a corrupted carry, a false masked law, reuse of a parameter under multiple masks, Boolean parameters, mixed domains and an independently substituted implementation. Altering one schedule while leaving the compact circuit unchanged must invalidate the connection to execution.

## Backend certificates

The same carry chain also expands during backend validation. The method returns a five-bit sum, so the table for that method should compare the two full 32-bit returns. It cannot assume either return equals one. Retain the existing method typing check, frame check and per-artifact obligations. The table replaces just the preservation proof for methods with a sound projection. Identical bodies can still use reflexivity. Test the certificate both through the compiler verifier and by changing the unfused body independently of the row evaluator.
