# SATOR language and verification design

This is a research specification. A feature needs a checked model before implementation and evidence about the actual implementation before a verification claim. The design covers more than the current implementation.

## What counts as a correct program

A program starts from a reviewed interface, a description of the allowed effects and a set of laws over its inputs and outputs. The implementation may come from a human or an AI. Neither author can expand the set of trusted axioms. A proof can catch a violation of the laws. An incomplete specification can still admit an unwanted result.

Three different judgments matter.

| Judgment | Evidence | Failure that it should catch |
| --- | --- | --- |
| Well formed | A derivation for the source, including types, scope, use counts and effects | Passing a shared port where a unique port is required |
| Correct against a contract | A proof for every original obligation, under the declared assumptions | A function that works on test vectors and violates an untested case |
| Preserved by compilation | A refinement proof from the checked source through the linked image and the target machine | A wrong operand order in a fused subtraction |

Keep the judgments separately visible. Verification must identify the exact program, specification, assumptions and target. A failure at one level cannot yield a success verdict at that level.

## Surface syntax and elaboration

Use UTF-8 text with the `.sator` extension. The surface language takes cues from [Crystal method restrictions](https://crystal-lang.org/reference/latest/syntax_and_semantics/type_restrictions.html) and [expression-valued branches](https://crystal-lang.org/reference/latest/syntax_and_semantics/if.html). Crystal permits generic instantiation from use sites. Unrestricted specialization complicates checking a public interface in isolation. Require explicit types at module boundaries and infer locals from their single definitions. Preserve line and byte ranges for diagnostics. Resolve all identifiers before lowering and use scoped binder indices in the core.

The initial grammar under study is as follows. The notation uses braces for repetition and brackets for optional parts.

```ebnf
unit        = { import | method | law }
method      = "def" name "(" [ parameters ] ")" ":" type newline body "end"
parameters  = name ":" type { "," name ":" type }
body        = { name "=" expr newline } expr newline
expr        = atom { operator atom }
atom        = name | literal | "(" expr ")" | call | branch
call        = name "(" [ expr { "," expr } ] ")"
branch      = "if" expr newline body "else" newline body "end"
law         = "law" name "(" [ parameters ] ")" newline expr newline "end"
```

Use longest-match operators and reject chained comparisons. Binary arithmetic and bits bind more tightly than equality. Keep calls with parentheses unambiguous. Require a final expression in each arm. A branch is typed only for a Boolean guard and equal arm types. Both arms must return the same outstanding linear resources. Pure total terms admit speculative evaluation. Effects and possible divergence require control dependence.

Use fixed-width unsigned words with explicit wrapping operations in the core. In particular U32 arithmetic is in the ring modulo 2³², comparisons are unsigned and Bool values encode as zero or one. Expose checked arithmetic separately for lengths, addresses, allocation and shifts. These must never silently inherit modular size arithmetic. Width-indexed bits, product and sum types, closures, shape-indexed tensors and dependent propositions extend the core. Keep Nat distinct from machine words. Require exhaustive matching on closed sums. Lower a closure to an environment with the multiplicity of its captures. A reusable closure must have reusable captures.

## Proof language

[Lean's type system](https://lean-lang.org/doc/reference/latest/The-Type-System/) separates elaboration from a small kernel. Use that separation for SATOR. Keep separate universes for computational types and propositions. Require positive inductive definitions, capture-avoiding substitution, well-founded recursion in proofs and typed equality elimination. Erasure removes proofs only after checking that executable choices cannot depend on erased data. Separate unrestricted runtime recursion from total definitions that can reduce inside types. A bounded evaluator may report unknown, never success on exhausted fuel.

Begin with a decidable proof fragment for universal finite word laws. Proof checking may use normalization, bit-blasting or checked derivation trees. A search procedure is expendable. For any accepted derivation the kernel must prove that evaluation yields true in every well-typed environment. Extend the logic with conjunction, implication, inductive data, quantification and dependent equality. Each extension must preserve substitution, subject reduction, progress, normalization of the proof fragment and absence of a closed proof of false. Require explicit premises for effects and partiality.

### Guarding a specification written for an AI

1. Store the reviewed obligations independently of the candidate. Resolve names and types once. Compare complete canonical trees, including transitive definitions used in propositions, import identities and preconditions. Hashes are cache keys. Exact content is the authority.
2. Admit the candidate only into the declared implementation slots. Reject missing, duplicate or shadowing definitions, changes of ABI, additional trust assumptions and any attempt to replace the contract. A candidate with no checked laws must never earn a proof verdict.
3. Bind each proof to its actual function body and to the complete quantifier domain. Resist vacuity by checking reachability of finite preconditions and reporting unsatisfied or unproven premise consistency. Give source ranges, missing obligations and checked counterexamples to the author.
4. Accept only a closed proof term in a restricted kernel or a certificate rechecked against the exact program. Prevent candidate text from injecting host-language code, tactics, imports, macros, compiler options or native evaluation. Proof generation has no authority to declare success.
5. Recheck on cache misses and after specification, target or dependency changes. Test modified goals, omitted cases, forged certificates, mutual recursion through a helper, retries after a failed proof, and misleading output text.

[Validating a Lean proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) describes how holes introduce assumptions. Pin the toolchain, make warnings fatal, inspect the transitive axioms of theorems and disallow ad hoc axioms, holes and native decision procedures in the verification path. Audit definitions as well as theorems. A constant true checker can satisfy a poorly stated claim.

## Trust and refinement

[CompCert's semantic preservation statement](https://compcert.org/man/manual001.html) compares observable behaviors. The [contract-to-process case study](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/refinement/README.md) describes assumptions on the scheduler, resources and Linux. Its [threat model](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md) illustrates why checking an intermediate term leaves parsing, elaboration and the final writer in the trust boundary.

Define semantics for parsed source including lexical scope, evaluate the core independently, and prove a correspondence between them. Validate actual generated bytes against a model independent of the emitter. Treat proofs about a Lean compiler as claims about that compiler. A Rust implementation needs a checked translation certificate or its own refinement. Differential tests measure agreement on tested inputs. They cannot establish this refinement.

For pure functions preserve the exact value for every accepted input. For partial and concurrent programs specify traces of visible effects, divergence, deadlock, fairness, cancellation and resource failures. A theorem allowing immediate resource exhaustion for every input is inadequate as a progress guarantee. Establish finite resource bounds where possible and test successful runs. Keep OS behavior, foreign calls, accelerator drivers, the theorem statements and hardware conformance visible as assumptions. Track timing leakage separately from memory safety.
