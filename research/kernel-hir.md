# Type checking mutable kernels

The [kernel semantics](kernels.md) include two forms of array parameter. An immutable slice allows many readers. An exclusive slice can be updated and passed to a nested call for a shorter borrow. Array values allocated by a buffer, an array-returning method or a parallel map have one owner. At method return the owner can transfer its array to the caller. Keep lexical locals as distinct bindings. A first assignment in the current scope introduces a local when no outer binding is visible. A later assignment updates the existing binding and must preserve its type. Forbid shadowing by counters and disallow reassignment of a loop counter. A tuple contains only copyable elements. Nested arrays can store owned rows for partitioned computations.

## Borrow checks

Track outstanding loans during argument evaluation in source order. A shared loan prevents a mutable loan until the call returns. An exclusive loan prevents all other uses of its owner until the call returns. Check the actual declaration's access before reborrowing. An immutable slice cannot be the source of a mutable loan. Protect a base array while reading its index expression. Keep the [Rust borrowing rules](https://doc.rust-lang.org/book/ch04-02-references-and-borrowing.html) as an independent check at emission.

An ownership transfer is legal when the method returns a fresh array or a named owned array. An alias obtained by a slice parameter or by indexing a nested array cannot move out of the borrowed context. Reject assigning buffers by naming an existing owner elsewhere. A whole-value swap requires two different writable locals with the same type. An indexed write requires writable storage and a matching element type. An expression may read the same element while computing the right hand side if no prior exclusive loan is active.

A parallel worker's first parameter is the logical U32 index. Reject any worker declaring exclusive slice parameters. Reject passing an exclusive slice as an extra argument. Capture only copyable values and shared array views. Require a parallel sum worker to return `U32`, `U64`, `I32`, `I64` or `Nat`. Reject Unit elements in parallel maps. The element computations themselves are subject to the scalar and storage checks in the kernel model.

## Indexed assignments

Follow the [Rust assignment order](https://doc.rust-lang.org/reference/expressions/operator-expr.html#assignment-expressions). Evaluate the value first, then traverse the place from its root. The index of a write can inspect the same buffer. Evaluating it under an exclusive reference would conflict with that read. Save the value and each index in a local before taking an exclusive reference. At each nonfinal index borrow the selected row immutably to check the bounds before evaluating the next index. Reuse the saved indices on the final write. A failed value, failed index or missing row must stop the computation at the original point. Each expression runs once.

The index proof in [KernelHir](../proof/KernelHir.lean) compares a direct traversal with saving and replaying a path. It records state changes even when an expression fails. The root is read after the value has been computed. Probes are pure and stable for that snapshot, since index expressions can borrow the destination only for reading. The final write checks its own index. The language's loan checks and the Rust compiler are responsible for enforcing this stability in the implementation.

## Frontend bounds

Apply limits to source bytes, tokens, AST depth and size, type depth and expanded tuple widths. Bound repeated inferred type expansion independently from the length of the source annotations. Distinguish integer, hexadecimal and decimal float literals at their original offsets. Require an adjacent decimal point with digits on both sides to avoid interpreting tuple field syntax or a counted range as a floating-point literal. Treat unknown names, unsupported operators, wrong call signatures, mismatched branch returns and a reachable end of a value-returning method as errors.

The [formal argument](../proof/KernelHir.lean) establishes exclusivity for the loan list abstraction, sharing of parallel inputs, preservation of assignment types and lexical scope removal. This model assumes accurate binding identity, representation and evaluation order. Ownership paths are restricted to avoid untracked aliasing. Full Rust source emission and runtime behavior require separate checking.
