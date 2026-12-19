# C and Rust interoperability

## Contract at the boundary

The scalar library path takes explicit, one-line declarations beginning with `extern c` or `extern rust`, followed by an ASCII symbol, parenthesized named parameters and a result annotation. Both forms use the target C calling convention. The origin tag records where the implementation comes from. A Rust dependency must export an unmangled `extern "C"` function. [The Rust reference](https://doc.rust-lang.org/reference/items/external-blocks.html) gives no stability guarantee for the native Rust ABI. The generated Rust declarations belong in an unsafe external block. Calling them requires the host to establish the contract.

Use exact-width `uint32_t` in C and `u32` in Rust. A word passes unchanged. Normalize a Boolean arriving from outside to zero for zero and one for nonzero. Normalize a Boolean returned by a foreign function before passing it to a scalar operation. This avoids trusting the host to produce a valid in-memory Rust Boolean. Validate the number, order and types of source arguments. A matching native symbol alone cannot prove ABI compatibility.

The foreign interface assumes matching prototypes, target data layout, calling convention, loader resolution and object lifetime. It also assumes enough stack, normal returns, no exceptions or panic crossing the boundary, no reentrancy violations and no corruption of caller state. [The Rust FFI guide](https://doc.rust-lang.org/nomicon/ffi.html#ffi-and-unwinding) describes the consequences of unwinding across an incompatible ABI. Do not accept pointers, object ownership, variable arguments or callbacks on the scalar path. An arbitrary host function remains trusted even with this restricted signature.

## Sequencing and branch selection

C11 [committee draft N1570](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf) sections 6.5 and 6.8 distinguish unsequenced subexpression evaluation from full expressions separated by sequence points. Emitting nested calls as C argument expressions could reorder effects. Give each invocation one full statement and evaluate argument-producing statements in source order. Copy the resulting scalar temporaries into the call. An unused call may still change the world.

Track the source positions of a branch's two instruction intervals during elaboration. Give the join its own variable. Execute the guard once, run exactly one arm in its own scope and assign the join variable inside that arm. Do not let an eager scalar select dispatch both foreign calls. Keep these extra boundaries out of the ordinary pure path. Reject foreign declarations in pure and proof inputs. Reject laws in the library input, so producing a library can never issue a verdict on a law.

The Lean model treats the host as stateful. Each foreign call records its symbol, ordered argument words and raw reply. Its state is threaded through a block. Model exports as normalizing the entry arguments, executing the selected statements, and converting the result to its public representation. Prove expression and statement execution agree on both the result and the world, including the trace, under the stated calling assumptions.

## Symbol and arithmetic constraints

Use the `st_` prefix for exports and reserve separate generated names for lexical slots. Reject names that are unsafe in C source and names that collide with internal namespaces. Require simple ASCII symbols, protect against macro expansion, and reject C keywords and reserved library families. A user of a nonportable symbol can provide an explicitly named C wrapper. Check the actual host for additional runtime symbol conflicts. Do not insert source comments, paths, local names or arbitrary type text into generated C. Limit name widths and argument counts against C11 section 5.2.4.1. Keep generated statements bounded in size and avoid exponential expression expansion.

C11 sections 6.2.5, 6.3.1.1 and 7.20.1.1 describe unsigned arithmetic, integer promotion and optional exact-width types. Require eight-bit bytes, an exact-width unsigned 32-bit type and a 32-bit unsigned int. These conditions exclude accidental signed arithmetic from promoting a 32-bit unsigned value to a wider signed int. Signed overflow would violate the word semantics. Reject unsupported targets during compilation. Comparisons use unsigned inputs and produce zero or one.

## Packaging and evidence

The emitted C11 source is a separate interoperability path. An external compiler and linker are dependencies of that path. Use position-independent code for ELF shared libraries and [default visibility](https://gcc.gnu.org/onlinedocs/gcc/Common-Attributes.html) for exported symbols. Use [explicit DLL exports](https://learn.microsoft.com/en-us/cpp/build/exporting-from-a-dll-using-declspec-dllexport) on Windows and [dynamic library linking](https://developer.apple.com/library/archive/documentation/DeveloperTools/Conceptual/DynamicLibraries/100-Articles/CreatingDynamicLibraries.html) on macOS. Supply independently built foreign objects at link time. A C header and Rust extern declarations describe the exported entry points.

Inspect symbols in the produced image, then call it from separately compiled C and Rust processes. Exercise cases where both branches change the world in different ways. Measure call order, call count, boundary values and returned bit patterns. Check that a missing import fails during linking when undefined symbols are forbidden. A cross-built image is evidence of packaging. Loader and execution checks require a compatible system. The modeled theorem covers structured statement semantics. The C printer, native toolchain, loader and imported functions remain separate assumptions.
