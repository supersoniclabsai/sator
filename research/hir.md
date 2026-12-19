# Elaboration and the high-level representation

The frontend should answer two separate questions. Which binding does a name denote? Does using its value at this position satisfy the type and ownership rules? Compilation should yield a program whose answers are explicit and which has no ambiguous names left.

## Parsing and diagnostics

The scalar source language follows the grammar in [language.md](language.md). Definitions have explicit parameter and result types. Laws have an implicit Boolean result. Use the same expression parser for both. Files supplied together form one compilation unit. External object imports are a separate linking operation.

Use ASCII identifiers, including underscore, and preserve UTF-8 source offsets. Permit UTF-8 text in line comments beginning with `#`. Reject invalid characters at their actual position. Normalize CRLF and LF as line boundaries, retaining byte offsets into the original input. Keep comments and whitespace separate from tokens so they cannot join two operators. Use longest match for `==`, `!=`, `<=`, `>=`, `<<` and `>>`. Parse decimal literals with overflow detection. Keyword recognition uses complete identifier tokens.

[Precedence climbing](https://craftinginterpreters.com/compiling-expressions.html) uses a minimum binding strength for each recursive call. Parse a left-associative operator's right operand at the next stronger level. Keep the accumulating left side as a value ID so long chains take constant parser stack space. In descending order use multiplication, addition and subtraction, [fixed-width shifts](widths.md), bitwise AND, XOR, OR, then comparison. A scalar shift takes a single literal count. Require parentheses around a comparison used as an operand of another comparison. Assignment is a statement and cannot appear in a condition. Parse complete files, rejecting trailing input. Bound input size, token count and nested recursion to make malformed files predictable.

## Name resolution and calls

The [Rust compiler guide](https://rustc-dev-guide.rust-lang.org/hir.html) describes a high-level IR after name resolution and desugaring. [LLVM's well-formedness requirement](https://llvm.org/docs/LangRef.html#well-formedness) needs definitions to dominate all uses. For this total scalar path a method body is a straight-line definition sequence. Its dominance relation reduces to comparing indices.

Read all method signatures before checking bodies. Distinguish global method names from lexical bindings by requiring parentheses for calls. Use one declaration namespace for functions and obligations. No two declarations may share a name, including across files. A law cannot be called as a function. IDs index the method table in declaration order, independent of the order in which bodies are checked. An explicit traversal must reject cycles, including cycles in unused methods. A successful topological ranking gives every caller a strictly greater rank than its callees. This proves that no call path returns to its origin and supports an inductive interpretation of methods as total functions.

## Lexical scope and value order

[Crystal's branch typing](https://crystal-lang.org/reference/latest/syntax_and_semantics/if.html) allows a local to have a union type after a branch. The scalar path has an explicit join value and a lexical scope for each arm. Require matching arm types. Permit local names in disjoint arms to coincide. Reject redeclarations in a live scope. A local's initializer uses the original scope, preventing accidental self-reference. Restore the outer bindings when leaving either arm, while retaining the emitted values.

Model an expression as a reference, a lexical let, or a primitive with ordered operands. A branch is a select primitive over a Boolean guard and two independently scoped expressions. Pure total operands allow eager evaluation. A call may use this representation only under that same contract. Future effects, trapping operations and unbounded recursion require a control-flow representation. Their untaken branches must never be speculatively executed without separate evidence.

Parameter slots start at zero. Emit each primitive after its operands. A lexical alias refers to an existing slot. This is safe for immutable copyable scalars. Copy and erasure of linear values will need separate use derivations. Lowering must preserve the existing slot prefix so a later operand cannot invalidate an earlier operand. It must also yield a valid result slot even when the whole body just names a parameter.

## Contract isolation

Keep implementation sources and independently reviewed law sources in separate parser inputs. Require at least one law in the reviewed set. Reject laws in implementation inputs, method definitions in reviewed inputs and duplicate names across both sets. This prevents a candidate from adding an easier law under an expected name. Validate every call made by the reviewed obligations. Preserve all obligations in their original order. Type checking a law establishes its type only. The statement can still be false or too weak. Protecting the actual reviewed file and checking the proof are separate responsibilities.

## Evidence boundaries

The Lean model covers lexical bindings and their value slots, scalar overloads and calls under a signature contract, eager expression lowering, strict rankings for call graphs and the declaration split for reviewed obligations. Its central claim is semantic. For a related lexical environment and initial slot prefix, successful lowering implies that evaluation succeeds, produces a value of the inferred type and agrees with executing the emitted instructions at the returned slot. The proof must also account for the instruction count and the intact prefix. The model begins at syntax trees with resolved method IDs. Lexer boundaries, precedence parsing, source locations, Rust allocation and the correspondence of Rust output to the model need further evidence. Test malformed inputs at each of those boundaries without relying on successful examples as proof.
