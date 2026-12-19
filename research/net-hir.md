# Recursive methods and checked function values in source

## Scope and syntax

The dynamic source mode compiles a closed group of methods to the [dynamic net dialect](dynamic.md). It is distinct from the acyclic scalar domain used for universal laws. A recursive method may exhaust resources even when its types check. A source group must declare every method with `net def`. Reject ordinary declarations, foreign effects and laws in that group. The separate entry point makes recursion an explicit decision. The host accepts only scalar inputs and results.

Use the [Crystal procedures convention](https://crystal-lang.org/reference/latest/syntax_and_semantics/literals/proc.html) of an arrow for a function value and a `.call` method for invocation. Here the target name follows the arrow and the parenthesized values bind a prefix of its parameters. Remaining parameters comprise exactly one unsigned 32-bit input. Its result must also be an unsigned 32-bit word. A `Fn` may be passed, returned, chosen by a conditional or invoked more than once. Captures are immutable scalar values, up to eight in declaration order. Capturing another procedure would require a different environment representation. For now reject this case.

```ebnf
group      = method { method }
method     = "net" "def" name "(" [ params ] ")" ":" kind newline body "end"
params     = name ":" kind { "," name ":" kind }
kind       = "U32" | "Bool" | "Fn"
body       = { name "=" expr newline } expr newline
expr       = term { operator term }
term       = atom { "." "call" "(" expr ")" }
atom       = name | literal | "(" expr ")" | call | "->" call | branch
call       = name "(" [ expr { "," expr } ] ")"
branch     = "if" expr newline body "else" newline body "end"
```

Use the scalar precedence and comparison restrictions for arithmetic, bitwise operators and comparisons. The two shift operators and narrow types remain in the static path. Reserve `net`, `Fn` and the `__st_` prefix. Collect all method signatures first, including methods in other files. Calls require exact types and up to sixteen arguments. The generated arm methods follow all source methods and cannot be referenced by name in source. Local scopes end at their enclosing body. Disallow rebinding a live name. A direct call always names a global declaration. A local procedure requires `.call`.

## Strict calls and selective branches

A complete net reduction drains all active pairs. Eagerly building both arms of a conditional would therefore run an unchosen recursive call, even if a selector later erased its output. Arrange for a conditional to install only one arm. The resulting method still executes assignments whose results are discarded and evaluates all arguments of every installed call. There is no promise of source-order scheduling of independent pure operations.

[Lambda lifting](https://www.microsoft.com/en-us/research/publication/implementing-functional-languages-a-tutorial/) turns local definitions into top-level procedures with explicit free variables. Apply that transformation independently to each conditional pair. Elaborate the guard in the enclosing method and both arms in disjoint lexical scopes. Temporarily number both arms from the first unused enclosing slot. Lift nested conditionals first. Gather the union of external slots actually read by either body or its result. Sort by slot number and include each slot only once even when different names alias it. The arm parameter lists are identical. Their order is independent of hash table iteration. A branch can carry up to fifteen such values in addition to its Boolean guard, including first-class procedures.

Let the initial arm slot be b and its ordered external slots be C. Replace an external reference i by its index in C. Replace a local slot i by the length of C plus i minus b. Leave declaration indices intact. Emit two checked arm methods with this layout and the same result type. Emit one branch in the enclosing code, with the guard, both generated targets and the C tuple. The underlying net emitter accounts for repeated and unused slots by inserting explicit copies and erasures. A target that ignores some parameters drains their erasers. No call contained in its sibling is installed.

## Evidence

Model a source body after lexical resolution as ordered single-assignment primitives with a result slot. Check literal, scalar, direct call, prefix binding, application and selective branch types against a shared signature table. Give recursive definitions a bounded interpretation by induction on call depth. Show that a successful evaluation of a checked call returns the declared type, including closures with valid immutable captures. This logical depth is independent of the interaction machine's physical step budget.

Prove that the arm transformation preserves each scoped read under the slot renaming. Use the same agreement relation on type contexts to show that a checked arm has the same result type under the compact parameter list. Show preservation of the whole arm evaluation, including failure, for an arbitrary partial call environment. This captures the effect of nested or non-terminating calls without requiring an unconditional termination argument. The branch primitive invokes only the selected lifted arm. Reuse the [machine proofs](../proof/Dynamic.lean) for call readiness, matching captures, linear leaves, endpoint wiring and physical fuel.

The proofs begin with resolved primitives and assume the checked method table or the stated free-variable and scope conditions. Lexing, lexical name resolution, primitive code generation, physical resource accounting, linkage and execution of the emitted Rust remain separate evidence obligations. Test the emitted assembly and direct module path, selected and unselected recursion, self and mutual calls, captured and returned procedures, shadowing, signature failures, numeric overflow at parse time and resource exhaustion.
