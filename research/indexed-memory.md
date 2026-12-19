# Contracts over indexed memory

A contract for a routine that updates a collection needs the initial state, its final state, the set of addresses the routine may change and the relationship between pointers. Proving a scalar arithmetic expression inside the routine leaves most of these questions unanswered. Base the contract on full states and quantify over the length. [Dependent functions](https://lean-lang.org/doc/reference/latest/The-Type-System/Functions/) express each pointer as an inhabitant of a type indexed by the row count. [Rust's exclusivity rules](https://doc.rust-lang.org/reference/behavior-considered-undefined.html) motivate keeping ownership separate from a logical index. The [AnTT primer](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/docs/primer.md) describes indexed records, arithmetic obligations and proof terms.

## Type and effect discipline

A checked procedure takes a natural count, one or more owned arrays with that count, optional indices into specific arrays and scalar inputs. The element can be a word or a record containing words and other records. Assign a disjoint interval of columns to each parameter and each nested field in declaration order. The entire layout has a positive static width. Reject duplicate fields, forward or cyclic layouts, an unbound length, a pointer with the wrong origin and writes through a read-only view. No integer can be reinterpreted as an address. A caller must provide an in-range index. No address escapes, and no resize, free or reallocation occurs during a call. Two indices in the same array may alias unless a declared precondition rules that out.

Check input shape, resource limits and preconditions before mutation. A capability to write a column can name one pointer or all rows. An assignment requires a matching capability, even if the value is restored later. Independently prove the frame condition that every other cell has its original value after the complete program. Arithmetic on stored unsigned words is modular at the declared field width. Array sizes and linear offsets use checked host arithmetic. No address calculation inherits the word semantics.

## Operational model

Represent a physical word address by a member of `Fin (n * k)`, where `n` is the dynamic length and `k` is the static width. The address of row `i`, column `j` is `i * k + j`. Show that two valid addresses are equal precisely when their rows and columns are equal. Define the observation of a flat store to be its array of rows. A point update reads the current store and changes its destination. A sweep applies a local transformation to each row. A step can read and update multiple fields and retain intermediate values, but cannot read another row mid-sweep. Pointer updates outside a sweep may read other rows. Ordered combinations include several sweeps and point updates.

Prove by induction over the finite traversal that the in-place update loop agrees with simultaneous row transformation. Prove a refinement by induction over a list of commands. Quantify over arbitrary initial flat storage and arbitrary functions of the declared types. A loop with zero rows has no effects. Reversed or overlapping point writes retain their actual order. Derive postconditions from the executed list using the refinement, and require evidence that the precondition is satisfiable. A rejected obligation must stop publication of a verified build.

## Independent evidence

The generated Lean statement binds the body, inputs, preconditions, frame and user postconditions. A complementary AnTT check derives the bounds of each concrete access in a uniform sequence, including accesses in loops of arbitrary length. Deliberately alter an index, field, precondition, postcondition and intermediate update in separate tests. Confirm negative controls fail at the intended assertion. The proof boundary includes parsing, the conversion to these logical terms, serialization, the native compiler and system allocation. An indexed pointer to owned memory does not confer permission to dereference an address received from C.

## Checking a procedure

[transfer.sator](../examples/transfer.sator) moves an unsigned amount between two records. A pointer denotes a row of the named vector. The type `Fin(n)` instead permits indexing any vector of length `n`. Arithmetic wraps at the field width, so this is a counter update, unsuitable for monetary balances without an additional range check.

```crystal
struct Point
  x : U64
  dirty : U32
end
checked def move(n : U32, xs : MutVec(Point, n), src : Ptr(xs), dst : Ptr(xs), amount : U64) : Unit
  requires src != dst
  writes xs[src].x, xs[dst].x
  ensures xs[src].x == old(xs[src].x) - amount
  ensures xs[dst].x == old(xs[dst].x) + amount
  xs[src].x = xs[src].x - amount
  xs[dst].x = xs[dst].x + amount
end
```

Run the following commands from a checkout with the tool binaries on the path. Set `SATOR_LEAN` to the trusted Lean 4.36.0 executable if necessary.

```sh
sator check examples/transfer.sator
tenet prove examples/transfer.sator
sator run examples/transfer.sator -- 2 10,0,20,1 0 1 3
sator build examples/transfer.sator
```

The result is `7,0,23,1`. The second and fourth words are the original `dirty` fields. The length comes first. Each vector consumes one argument with its fields in declaration order for each row. For zero rows pass an empty string. A binary prints each mutable vector on its own line. Make the source its own project or add a `build do` block with `emit :binary, :proof`. The resulting native executable runs independently of Lean.

Use [binary records](indexed-bytes.md) for long inputs. For example, after `sator build examples/transfer.sator -o transfer` on Linux, this sends two rows, two indices and one amount.

```python
import struct
import subprocess

request = struct.pack("<IQIQIIIQ", 2, 10, 0, 20, 1, 0, 1, 3)
reply = subprocess.check_output(["./transfer", "--raw"], input=request)
assert struct.unpack("<QIQI", reply) == (7, 0, 23, 1)
```

The operating system can limit the size of a command before the executable sees its inputs. For example, [CreateProcessW](https://learn.microsoft.com/en-us/windows/win32/api/processthreadsapi/nf-processthreadsapi-createprocessw) on Windows accepts at most 32,767 UTF-16 code units for the entire command line, including the terminating null. Shells may impose smaller limits.

[shift.sator](../examples/shift.sator) combines a read-only vector with a nested mutable record and uses two loops. `writes b[*].point.x` permits that field at every row. `ensures forall i in 0...n, ...` quantifies over every valid index. Each row sees the two updates in program order. [Fusion](indexed-schedule.md) lets the runtime visit each row once. The [dispatch policy](indexed-dispatch.md) assigns disjoint ranges to workers. The word `old` always refers to the state before the first command. Within a loop, a local binding keeps the value it read even if a subsequent line updates the same field. Named pointers are available outside the loop. The example covers both the empty vector and arbitrary row counts in Lean.

For a separately reviewed specification, copy the record declarations and signature into a second file. Replace `checked def` with `contract def` there and keep only its `requires`, `writes`, `ensures` and `end`. Remove the contract clauses from the implementation. Use `tenet prove main.sator --contract reviewed.sator` or put `contract "reviewed.sator"` in the build block. Both files must agree on procedure name, parameter order and names, field paths, element type, widths, mutability and pointer origins. A review file cannot supply executable statements.

## What is proved

The [model](../proof/IndexedMemory.lean) covers point stores, in-place sweeps and ordered lists of either. `refines` connects each executed list over flat memory with its row model. `tenet lean` prints the actual translated program and proof obligations for inspection. `tenet prove`, `sator run`, `sator rust` and `sator build` check them before emitting code or running a procedure. `sator check` performs the syntax, type and effect checks alone.

* `stFeasible` exhibits a length and pointer assignment satisfying the precondition. Contradictory pointer relations fail even if their implication would be true.
* `stProgram` quantifies over all lengths, bounded positions, scalar words and initial flat stores satisfying the precondition. It proves both the frame condition and every postcondition after the last command. The checker audits the dependency report of each theorem.
* `stExpansion` equates the expanded schedule with the original list of commands. `stScheduled` transports the postconditions and the frame to legal visits.
* `stResponse` compares the mutable output bytes of the scheduled and source programs on a decoded request, under the same preconditions and completion hypothesis. The [execution model](../proof/IndexedExecution.lean) installs the decoded vector cells. Indices and scalar parameters are universally quantified. Their binding to the corresponding input words, the [streaming implementation](../src/tenet/indexed/stream.rs) and OS writes remain trusted.
* `requires` compares row positions. The expression language for stored values and postconditions has unsigned arithmetic `+`, `-`, `*`, bit operations `&`, `|`, `^` and the six comparisons `==`, `!=`, `<`, `<=`, `>`, `>=`. All operands in one expression have a common U32 or U64 width. The solver can reject valid but difficult statements.

This fragment admits one `checked def` returning `Unit`, up to 48 parameters and 64 scalar columns across all regions. Input storage in the executable is limited to 1,048,576 cells. The source checker also bounds expression depth, actions and layout expansion. It excludes arbitrary pointer arithmetic, calls, recursion and unbounded loops. The port from source to typed terms and the native lowering remain trusted. The proof does not cover the object bytes of these procedures.

## Independent AnTT access checks

On Linux, build the `antt` and `antt-core` tools from the [tested source revision](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt) using its pinned toolchain. Keep LF line endings and symbolic links intact. Set `SATOR_ANTT_LIB` to the absolute path of its `antt/lib` directory. Set `SATOR_ANTT` and `SATOR_ANTT_CORE` to the binary paths if those tools are outside the search path.

```sh
tenet antt examples/shift.sator -o shift.antt
cargo test --locked --features antt-tests --lib tenet::indexed -- --include-ignored
cargo test --locked --features antt-tests --test indexed -- --include-ignored
```

For a single build use a project header like this one.

```crystal
build do
  name "shift"
  source "shift.sator"
  emit :binary, :proof, :antt
end
```

Run `sator build` next to this `sator.sator` and the source. The builder checks the Lean proof and both AnTT stages before publishing any of these products. AnTT checks a bound for each distinct typed load and store in the procedure body and an equality to the authorized address for each store. Repeated accesses share a bound. A sweep quantifies over every valid row. The lower and upper limits delimit the vector's columns within that row. The global limit is the row count times the full width.

The compiler creates a private project per invocation, permits only the native `nat` extension and supplies an empty cache. After `antt check`, `antt-core --kernel proved` rechecks the elaborated terms and prints `tenet.verified` with its dependencies. Missing kernel output, unapproved axioms and unavailable tools fail the build. The AnTT statement covers address calculations and permissions. Lean checks arithmetic postconditions and the whole-program frame. Both routes depend on the layout chosen by the parser, the translation, their respective tools and the declared native extension where used.
