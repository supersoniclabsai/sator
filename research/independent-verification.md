# Independent source and artifact verification

A correct proof about the wrong function can pass a backend check. For example,
both `x + 1` and `x - 1` change a U32 input, including at wraparound. If the
reviewer supplied the former, a package implementing the latter must fail
even though the law `main(x) != x` holds for both.

## Run it

Use Lean 4.36.0 and a trusted TENET installation. Select each original file,
the contract files and the entry yourself. The producer writes a new directory.
The verifier reads the existing files there without rebuilding them.

```sh
cargo build --locked --bins
export SATOR_LEAN="$(elan which lean)"
target/debug/tenet evidence examples/adder/ripple.sator \
  --contract examples/adder/spec.sator --entry ripple -o target/ripple-evidence
target/debug/tenet verify examples/adder/ripple.sator \
  --contract examples/adder/spec.sator --entry ripple --evidence target/ripple-evidence
```

Success prints `verified scalar ripple (1 law, 9 artifacts)`. A nonzero exit
means no verdict of acceptance. An unsupported feature, an exhausted budget
or a failed proof search does not establish a counterexample.

To separate the reviewer from the producer executable, run the same Lean
driver from a separately reviewed checkout. Python stages the trusted modules,
the selected Lean driver and, when requested, the candidate emitter in a
fresh directory before compiling the model. Repeated reviews in that
context use those copies. This path requires no Rust binary.

Keep the checkout trusted throughout the run. Staging reads files
sequentially. OPERA sources, runtime and hardware templates may still be
read from the checkout during a review. The snapshot prevents reloading a
changed Lean driver after the model was built. It does not authenticate a
checkout or lock all inputs.

```sh
python3 tools/verify.py examples/adder/ripple.sator \
  --contract examples/adder/spec.sator --entry ripple --evidence target/ripple-evidence
```

The standalone success line is `TENET_ACCEPT scalar 1`. The number counts
laws. The entry defaults to `main`. Supply files in the same order in both
commands. Repeat `--contract` for additional specifications. In this mode the
implementation may contain only methods and the specifications only laws.
At least one law is required across those specifications. Without that flag,
scalar sources may include inline laws. **Zero laws means translation checking
only.** A reviewer who requires a particular specification must provide it.
A true but weak, tautological or unrelated law is still a true law.

Use `--no-opt` on the producer for the unfused schedule and stack emitter.
Verification derives the plan from the evidence and checks it. A separate build, a copied file after modification or a different
entry needs its own check.

## Checking a standalone scalar Wasm file

For the [SATOR compiler](../opera/README.md), the unoptimized Wasm file
itself can serve as the entire compiler evidence. Select the entry, original
source and contract independently. The following commands use the same
trusted Lean driver. The Python command has no Rust dependency.

```sh
python3 tools/verify.py examples/adder/ripple.sator --entry ripple --contract examples/adder/spec.sator --wasm ripple-direct.wasm
target/debug/tenet verify examples/adder/ripple.sator --entry ripple --contract examples/adder/spec.sator --wasm ripple-direct.wasm
```

Without `--evidence`, Lean reconstructs the linked source schedule, requires
byte equality with its canonical Wasm encoding and replays the contracts.
It accepts at most 1000 parameters, 50000 slots and a 1 MiB image. The
[direct_sound theorem](../proof/Verdict.lean) states that the checked laws
hold and that the modeled module returns the source result on typed inputs.
The standalone mode accepts no proof scripts, optimization plans or observed
results. This verdict covers only Wasm. The trusted boundary includes source
selection, file reads, the independent parser and semantics, the Lean driver
and kernel. Actual Wasm engine behavior remains outside this theorem.

With both `--evidence DIR` and `--wasm FILE`, Lean verifies the full bundle
and requires the external file to match the checked module. This supports
optimized translations and observations. `external_wasm_sound` relates the
supplied bytes to the source result. A different but semantically equivalent
binary still fails the exact byte check. In either mode the caller must
ensure that the bytes subsequently executed are the reviewed bytes.

## Checking a standalone Linux executable

Supply `--elf FILE` with original scalar sources, the entry name and any
contracts. [Build and verify the example](../opera/README.md#linux-x86-64-executables)
from a reviewed checkout. No evidence directory or proof script is used.
The direct verifier accepts only the canonical unoptimized stack image.
The full bundle protocol remains available for optimized programs.

[elf_sound](../proof/Verdict.lean) checks typing, frame limits and equality
of the entire file through EOF, including the ELF headers, argument setup,
arithmetic body and output stub. Lean replays the supplied source laws.
[Artifacts.image](../proof/Artifacts.lean) establishes the modeled image
layout and the result of decoding and running the body from its actual
offset, starting with typed inputs in their stack slots.
[accepted_paths](../proof/LinuxBranches.lean) checks the branch opcodes
and relative displacements in the actual input blocks. The argument count,
initial digit, overflow, trailing character and Bool guards all target
the same exit-2 stub. The digit loop jumps back to the multiply step.
This covers where the branches land. Correct evaluation of their flags
and execution of the stub are still assumed.

The executable contains no source or contract identity. A different entry producing the
same bytes may pass its own review. The reviewer must select the intended
source and contracts.

[OperaLinux.agreement](../proof/OperaAgreement.lean) takes two successful
direct reviews on the same inputs. It proves equality of the four result
bytes for the decoded Linux body, the decoded Wasm module, an active
modeled GPU lane with matching arguments and the modeled combinational
circuit. This assumes the parser and language semantics, the Lean model
and kernel, execution of the checker, launcher and file I/O. The proof
does not execute the Linux loader, startup argument parser, output system
calls, physical processors, a Wasm engine, PTX or a synthesized bitstream.
Protect the reviewed files against replacement before execution.

## Checking standalone Verilog and PTX

Pass exactly one of `--verilog FILE` or `--ptx FILE` to `tenet verify` or
`tools/verify.py`. Supply the original sources, entry and any contracts,
as in the [OPERA examples](../opera/README.md#standalone-verilog-and-ptx).
These modes accept no bundle, compiler theorem, optimization hints, binary64
observation or additional target. The only evidence is the candidate file.
Lean reads the original files and checks the laws. A verdict with zero laws
makes no user-specified functional claim.

[device_sound](../proof/Verdict.lean) links acceptance to the selected
method, all supplied laws and exact bytes through EOF. The independent
[printers and semantics](../proof/TextBytes.lean) share a typed circuit
or scheduled instruction list. For typed arguments the circuit yields
the linked return word. For an active PTX lane with a well-typed input
column, the scheduled computation yields that same word independently
of the initial scratch registers and predicate. Column `lane` reads
argument `j` at word index `j * count + lane`.
[four_targets](../proof/OperaAgreement.lean) takes separate ELF, Wasm,
Verilog and PTX verdicts over identical sources, contracts and entry and
relates their four little-endian result bytes.

[OperaLanes.batch](../proof/OperaLanes.lean) accounts for the whole
modeled PTX batch. A lane traps exactly when it is active and its input
column violates a type check. The vector of results equals the linked
answers on active lanes and preserves previous values elsewhere if and
only if every active column is well typed. This includes zero-length
batches. The [synthetic model checks](../proof/OperaLaneCases.lean) use
512 active lanes, five Boolean inputs in two guard groups, malformed
values in each row, 32 inactive lanes and an empty batch. The model
represents a trap per lane. It makes no claim about CUDA error propagation.

The [source-only launcher](../proof/OperaApplication.lean) also checks
the entire MIR vector between the executed SATOR reader and writer.
A direct file review alone cannot identify a producer, reconstruct its
internal data or distinguish two sources with the same canonical output.
Keep source selection, host I/O and the reviewed Lean implementation
within the trust boundary. The proof does not parse general Verilog or
PTX or establish the printers against external language specifications.
It excludes assembler and synthesis behavior, device memory allocation,
launch geometry, drivers, resource limits, timing and physical execution.
The simulations exercise synthetic inputs and do not extend the theorem.

## Publication from OPERA

A closed scalar `.sator` build with `--verified`, an external contract or an
AREPO `verify` directive runs the independent check as well as the existing
law and backend checks. Before publishing any checked artifact, OPERA stages
the in-memory source and contract snapshots and the nine buffers from the
translation it will use. The returned law count must match the nonempty
obligations. All outputs of a project share one checked translation. An
unsupported source or failed check aborts publication.

This integrated path trusts AREPO to select files, strip build and require
directives, and preserve the program text. It also trusts the host to stage
those bytes and publish the reviewed buffers. Use the standalone driver
against reviewer-selected files to keep that boundary separate. Assembly
input is outside independent source verification. Backend-only `equiv`
without a contract or verification directive retains its original scope.
An NVIDIA assembler, CUDA host wrapper and subsequent FPGA synthesis
remain external to the scalar byte comparison.

## Check one observed output

Pass an observed word and the original ABI arguments alongside the evidence.
These commands all use the ripple adder and the bundle produced above.

```sh
target/debug/tenet verify examples/adder/ripple.sator --entry ripple \
  --contract examples/adder/spec.sator --evidence target/ripple-evidence \
  --result 31 -- 15 15 1
python3 tools/verify.py examples/adder/ripple.sator --entry ripple \
  --contract examples/adder/spec.sator --evidence target/ripple-evidence \
  --result 31 --arg 15 --arg 15 --arg 1
target/debug/sator run examples/adder/ripple.sator --entry ripple \
  --contract examples/adder/spec.sator --verified -- 15 15 1
```

The first two commands check a supplied observation. The third evaluates the
net, checks the resulting word and only then prints it. The integrated run
requires laws and inherits the build path's trust in AREPO. The independent
driver requires the exact arity and unsigned decimal words up to ten digits.
Bool arguments must be zero or one. The scalar ABI uses full 32-bit arguments
for narrow unsigned types and applies the source masks in the method.

[Observation.observation_sound](../proof/Observation.lean) proves that an
accepted word is well typed and equals both the independently elaborated
source result and the target schedule result on those arguments.
`Observation.backend_bytes` specializes the artifact agreement proof to
that word, including the native body, net, Wasm decoder, C ABI, RTL
and an active PTX lane with the corresponding inputs. The answer is
encoded as four little-endian bytes. This checks one completed invocation. It does not attest that a
particular CPU or GPU executed the code, check execution traces, establish
termination of the runtime, or validate the reported runtime counters.

## What acceptance establishes

1. [VerifySource](../proof/VerifySource.lean) tokenizes the original UTF-8
   sources, resolves signatures and local names, checks widths, lowers
   expressions and expands acyclic calls with argument substitution. This
   executable Lean reader defines the source interpretation for this check.
   It receives no Rust tokens, type annotations inferred by Rust or symbol table.
2. [Verdict](../proof/Verdict.lean) compares the complete, ordered, linked IR
   for all methods and laws against this independent reconstruction. It
   decodes the proposed optimized schedule with the original entry signature.
   `Certificate.typed` invokes `Core.check`. The theorem `types_sound` uses
   `Certificate.evidence` and `Core.check_sound` to derive well-typed results
   on every modeled input.
3. [The Lean driver](../verifier/Main.lean) builds a fixed proof obligation
   from constructors, enumerated operations, Booleans and decimal naturals.
   The kernel must check `Replay`, comprising equality of the entry results
   for all valid ABI inputs, `Native.Certified` for the actual x86 bytes and
   one proof of `Holds` per original law. A small masked domain can use
   [TruthTable](../proof/TruthTable.lean). Projection must be proved for
   arbitrary ABI words before exhaustive checking of up to 512 rows using
   `decide +kernel`. Other obligations use reduction and symbolic tactics.
   The driver audits the dependencies of the combined proof and soundness
   theorem. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
4. `Sator.Verdict.accepted_sound` proves that successful `derive`, a true
   `gate` and a kernel proof of `Replay` imply the exact source, contract,
   schedule and proof bindings, typed original results, every supplied law,
   equality of the supplied outputs to the independent encodings, and
   [Artifacts.Checked](../proof/Artifacts.lean) via `Artifacts.verified`.
   This includes modeled x86 execution, native wrappers and object slices,
   modeled Wasm execution, C, combinational RTL and active PTX lanes.
   Only the selected entry has an emitted translation. Other methods are
   checked in the linked reference and where they occur in the obligations.

## Evidence version 1

The [producer](../src/cli/evidence.rs) emits exactly fourteen regular files.
The driver rejects missing or extra files, symlinks to files, invalid UTF-8 in
text fields and noncanonical schedules. It never loads an evidence module,
executes a binary or accepts a Lean proof script from the bundle.

| File | Meaning |
| --- | --- |
| `sources`, `contracts` | Concatenated decimal UTF-8 byte lengths, LF and exact file bytes. Original paths come from the reviewer. |
| `source.ir` | `SATOR 1 ENTRY` line, then all `def` and `law` records with name, parameter and return tags (`w` or `b`) and linked schedules. |
| `target.ir` | Result index and one instruction per line. Only decimal words, bits, selects and the twelve named binary operations are permitted. Indices refer to parameters or earlier values. |
| `proof` | A `stack` or `registers DIGITS` line followed by the exact source and target IR. Each digit from 0 to 3 encodes flip and raw-condition bits. These are replay hints. Acceptance requires independent proofs. |
| `body.x86` | Raw scalar body checked against the schedule. |
| `linux.o`, `windows.obj`, `linux.elf`, `windows.exe` | Complete native objects and images, including headers and trailing bytes. |
| `module.wasm`, `module.c`, `module.v`, `module.ptx` | Exact Wasm bytes and C, Verilog and PTX text. |

The snapshots contain the source and contracts in clear text. Protect the
bundle accordingly. Authorship falls outside this protocol.
Keep the original inputs and the verifier under independent control.

## Current boundary

* Scalar definitions support Bool, U1 through U32, literals, masks, casts,
  literal shifts, arithmetic, comparisons, bitwise operators, immutable locals,
  conditionals and acyclic calls across explicit files. Widths are implemented
  with masks on 32-bit slots. No source-level theorem equates the reader to
  a second specification of the grammar or width rules.
* A separate extension accepts immutable `kernel def` trees over U32 and Bool
  with supported binary expressions, calls, returns and terminal two-way
  conditionals. The Rust producer routes the typed tree through the scalar
  emitters. Lean parses the original kernel, including its distinct operator
  precedence. Contracts use separate scalar law files. For these kernels
  `sator run --verified --contract spec.sator` also checks the observed
  output of the native CPU program. The command compiles and executes the
  kernel locally and withholds its answer until Lean accepts. Trust the
  local execution environment to run this program safely. This checks one
  returned word against the original kernel and certifies the scalar
  artifacts. The Rust executable itself is outside the artifact theorem.
* The scalar certificate excludes imports and project discovery, FFI,
  recursion, induction, mutation, loops, arrays, dependent signatures,
  tensors, F32/F64, parallel operators and general kernel code generation.
  There is no fallback to a weaker verdict.
* Current limits include 64 input files, 4 MiB per text field, 64 KiB of raw
  x86, 1 MiB per other artifact, 4,096 linked instructions per method,
  127 scalar parameters and 1,008 target slots. Additional parser, proof
  search, memory and recursion limits apply. Valid programs may be rejected.
* Trust the reviewed Lean definitions and reader, Lean kernel, standard
  library, runtime and toolchain, the I/O and numeric reification in the
  driver, and the selected launcher and its environment. The theorem is
  about the Lean acceptance relation. It does not verify the implementation
  of disk reads, process handling, quotation or the Lean VM. The Rust
  compiler's parser, optimization choices and supplied schedules are checked
  inputs. Use the standalone path if the producer binary itself is untrusted.
* Trust the original files, the chosen entry and stable file contents during
  checking and subsequent use. No claim covers concurrent replacement,
  the loader, system calls, physical hardware, external compilers, assemblers,
  linkers, GPU drivers, FPGA synthesis, timing or the correctness of the
  models relative to those external systems.

## Mutable bootstrap kernels

Use `tenet verify opera/compiler.sator --kernel --entry compile --wasm compiler.wasm`
to check the compiler itself. See [independent bootstrap review](../opera/README.md#independent-bootstrap-review)
for the standalone command, the supported subset and trust assumptions. This
checks the complete translation to canonical Wasm. To also replay the compiler
on its own source, use `--self-host` in place of `--kernel --entry compile`.
Lean reconstructs and decodes all methods and requires an identical output
module. This proves a fixed point for one input, leaving general compiler
correctness and real engine execution outside the claim. The count in this mode
is the number of source functions. Kernel replay does not accept laws.
The scalar and binary64 modes handle their own contract languages.

[Replay a mutable kernel](../opera/README.md#replay-a-mutable-kernel) with
`--kernel --replay INPUT OUTPUT`. [Invocation.sound](../proof/KernelInvocation.lean)
requires the canonical translation and equality of decoded and independently
lowered methods. The decoded program must return the exact output bytes
at the supplied input. The `execution` theorem exposes the input word array,
prepared methods, memory, execution and output construction. The `effects`
theorem checks the length and bounds of every vector, preservation of shared
vectors on return, and the complete final contents of every Mut parameter.
[KernelRegions](../proof/KernelRegions.lean) proves that the input vectors,
including length words, are pairwise disjoint, bounded by the heap start,
and their lengths can be read back at the computed addresses.
[KernelCells](../proof/KernelCells.lean) relates the actual Wasm address
helper to every input element at entry. It returns the corresponding
frame word on a valid read and traps for an out-of-range index. At exit,
each shared word must be unchanged. The proof locates each mutable word
in the output after the return value and all earlier mutable vectors.
These are entry and exit guarantees. They do not describe intermediate writes.

Input and output are bounded regular files of at most 2 MiB and 4 MiB
respectively. No pointers or code are supplied by the frames. A fresh
32 MiB linear memory starts with the input and zero padding up to the
2 MiB heap cursor. The decoder allows 4096 instructions per method.
Each modeled call has a budget of 64 million steps and 512 saved calls.
The interpreter models the checked runtime primitives. A real engine's
call stack, host ABI and allocation behavior remain external assumptions.

[Linear.run_eq](../proof/KernelLinear.lean) relates dense replay
to aligned, byte-addressed word memory throughout execution, including
allocations separated by writes. The explicit model runs the address
and allocation helpers from the canonical module. At each successful
step the cursor, allocated words and zeroed free region agree. Failed
runs agree on rejection when both use the allocated prefix.
[full_transfer](../proof/KernelLinearBounds.lean) proves that a successful
vector invocation also yields the same output words and transfer events
when direct access checks use the whole 32 MiB memory. No such converse
is assumed. [Invocation.linear_sound](../proof/KernelInvocation.lean)
connects the exact submitted frames to the aligned model.
[Linear.accepted_bytes](../proof/KernelLinearBytes.lean) also relates
the whole final memory byte by byte, using the frame's little-endian
encoding. An aligned store preserves all bytes outside its four-byte range. This is a
proof about the reviewed machine. Both interpreters share the dispatcher,
arithmetic, ABI and call limits. Neither models unaligned byte accesses
or arbitrary Wasm. The Lean evaluator and launcher remain trusted.

With `--compiler-wasm`, the [compilation proof](../proof/KernelCompiler.lean)
requires equality to the reviewed compiler image, reproduction of that
image, and reproduction of the client module from the client's source
using the same decoded methods. The original source check on the client
remains mandatory. The Rust relay embeds the compiler source. The Python
relay uses its own checkout. [OperaPipeline.kernel_application](../proof/OperaPipeline.lean)
connects direct source-only generation to the same reviewed client and
invocation. These checks assume stable inputs, the trusted reviewer,
its semantics and the file launcher. They establish neither correctness
for untested invocations nor general correctness of the source lowering.
The [regression test](../tools/check_kernel_invocation.py) includes a
synthetic compiler that reproduces itself exactly and emits a valid
subtraction module for an addition source. The two programs even agree
on the chosen input. The independent compilation check rejects it.

For a source-only build, [compile_sator.py](../tools/compile_sator.py)
runs the SATOR reader and any selected writer in Lean.
The [MIR check](../proof/OperaPipeline.lean) compares the full linked
scalar vector before calling the writer. A separate direct verdict checks
the final bytes and contracts. See [scope and commands](../opera/README.md#compiling-applications-directly-from-source).

For scalar and binary64 builds, the [optional stage review](../opera/README.md#rebuilding-the-compiler-stages)
uses a single reviewed compiler seed for all stages. The
[reproduction theorems](../proof/OperaRebuild.lean) combine the fixed
point, regenerated reader and writer images, decoding and stage executions
with the exact MIR or Wasm intermediate. The build runs the independently
translated methods. The proof establishes that the decoded methods are
identical, so their modeled execution gives the same result. This does
not verify the host Wasm engine. The [cross-check](../tools/check_rebuild.py)
compares the artifacts with Node and exercises a synthetic compiler defect
that changes only a writer build. The existing application verdict and
its assumptions still apply.

## Unified Wasm review

Use [`--unified-wasm`](../opera/README.md#one-compiler-module-for-three-wasm-targets)
to check a particular compiler invocation alongside an application verdict.
The Rust launcher embeds the reviewed OPERA sources and Lean code. The Python
launcher takes them from the reviewer's checkout. Lean independently joins
the original sources with the profile's fixed export and helper renamings. It checks the supplied
seed against that program and requires byte-identical self-compilation.

The [Lean machine](../proof/KernelMachine.lean) records direct calls from
the dispatcher with signature `Array(U32) -> Array(U32)`. It copies the
words from linear memory on entry and return, recording method indices and
direction. These records never come from compiler-controlled evidence.
At most four events are retained. An unreadable, empty or oversize vector,
extra transfer, unresolved stage, wrong order or missing call fails the
unified review. Other client executions project out the trace and retain
their existing result even when the trace is unavailable.

* For scalar programs, [Trace.scalar_sound](../proof/OperaTrace.lean)
  reconstructs the linked entry and its exact wire representation.
  [Trace.scalar_boundary](../proof/OperaTransfers.lean) requires the original
  request at `lower_linked`, the same reviewed MIR at its return and the
  `scalar_wasm` call, then the exact application Wasm on return.
* Binary64 requires one `lower64` call with the original request and
  its exact Wasm result. Bootstrap kernels require one `kernel_wasm`
  call with the unprefixed request and the returned module. This scope
  excludes nested calls and internal data structures of those methods.
* [OperaUnified](../proof/OperaUnified.lean) joins these facts with the
  separate build and direct checks for the same bytes. Scalar laws cover
  all modeled inputs. Binary64 laws cover the supplied invocation only.
  [Trace.kernel_boundary](../proof/OperaTransfers.lean) adds mutable replay
  guarantees when input and output frames are supplied.

Lean compares the application to the supplied bounded file and writes
the matched bytes, source and contracts under private names. A separate
application verdict reads those snapshots. Trust the reviewed models,
assembly of the private verifier, Lean execution and kernel, launcher,
path selection and private I/O. This leaves general compiler correctness,
all other invocations and execution on a host engine outside the proof.
The [synthetic regression](../tools/check_transfers.py) covers a compiler
that reproduces itself, changes a Bool MIR to U32 or alters a comment
before F64 lowering, and still emits byte-identical applications.

### Unified device review

The [portable profile](../opera/README.md#portable-compiler-with-device-writers)
adds a second invocation of the same decoded compiler. Its driver
passes the linked MIR or F64 Wasm to the selected embedded writer.
[Portable.scalar_device and Portable.fp_device](../proof/OperaPortable.lean)
show that both invocations reproduce the expected outputs, including
the reader input, reader return, writer input and writer return of the
device invocation. The second execution can reuse the first fixed-point
check because both the compiler source and its bytes are identical.
`observe` alone is insufficient. Single-device requests require the full first
verdict and still check the separate writer and the direct artifact.
The [synthetic fault test](../tools/check_portable_fault.py) changes a
comment before the scalar reader only during device compilation. The
mutant reproduces itself and both application files remain unchanged.

[Portable.scalar_artifacts](../proof/OperaPortableScalar.lean) and
[Portable.binary64_artifacts](../proof/OperaPortableFloat.lean) combine the three device reviews with a common application Wasm and
compiler. Each device execution must observe the same linked MIR or the
same F64 Wasm at its writer input. The scalar theorem relates modeled
results on typed inputs for an active lane with matching input columns.
The F64 theorem checks the supplied invocation, including its laws,
decoded ELF, PTX registers and circuit ROM. The RTL library is appended
separately. These theorems require the independent artifact verdicts
in addition to the compiler traces. They do not establish what physical
hardware did or prove every possible compiler invocation correct.

For [scalar targets](../opera/README.md#unified-scalar-targets),
[Trace.scalar_writer](../proof/OperaTrace.lean) ties the reproduced
writer to the same word sequence observed inside the compiler.
Both application Wasm and the requested output must pass their own
direct checks. When the three device checks hold for the same input,
[scalar_targets](../proof/OperaScalarTargets.lean) establishes one common
MIR, all scalar laws and agreement of the Wasm bytes, Linux stack
payload, PTX lane and combinational circuit models. The theorem assumes
typed inputs, an active lane and a matching input column. PTX and RTL
are checked against exact text and modeled schedules. It does not
verify the OS, external assemblers, synthesis, drivers or physical
hardware. The [synthetic swap test](../tools/check_scalar_targets.py)
checks two valid translations before exchanging their outputs.

A [binary64 device check](../opera/README.md#unified-binary64-targets)
also reproduces the selected writer from its SATOR source using that
same unified seed. This uses its unprefixed kernel path. The reviewer
requires exact translation and equality of the decoded writer methods
to the independently lowered ones. It checks the writer's output,
the supplied intermediate and final files, then runs the existing
target verdict on the matched snapshots. RTL review includes the
fixed hardware source bytes in addition to the generated wrapper.

[unified_targets](../proof/OperaUnifiedTargets.lean) composes ELF, PTX and
RTL verdicts for a common request, intermediate, compiler and result.
It connects the observed F64 lowering to the three reproduced writers,
their exact outputs, source evaluation, laws, the decoded Wasm and
x86-64 results, PTX register execution and the circuit ROM model.
Only the supplied invocation is covered. This leaves OS loading,
the host floating-point environment, a GPU driver, HDL synthesis,
physical routing and actual devices outside the theorem.

### Joint portable review

[Checked four-target builds](../opera/README.md#checked-four-target-builds)
and `tenet verify --all-targets ELF PTX VERILOG` use the same joint checks.
The caller supplies one source, an entry and optionally up to 63 contract
files. A build can construct the portable compiler with `--from-source`
or reuse an existing one. Verification additionally requires
the application Wasm and all three device files in the indicated order.
Both launchers use a single read of each input and one compiler identity.

* [reviewScalar_sound](../proof/OperaScalarReview.lean) ties the compiler's
  four observed MIR transfers to one independently read entry. Its
  `Evidence` hypothesis covers precisely the laws in the returned book.
  The [driver](../verifier/PortableScalarMain.lean) requires the same
  [kernel proof replay](../proof/ScalarReplay.lean) as ordinary scalar
  verification. No compiler-supplied tactic, identifier or proof script
  is interpolated. On typed inputs, the native stack payload, decoded
  Wasm, PTX active lane with matching columns and combinational RTL model
  agree on the encoded result.
* [reviewCall_sound](../proof/OperaCallReview.lean) binds the original
  arguments and result to the same decoded Wasm, ELF, PTX schedule and
  circuit ROM. Every F64 contract holds **at this invocation**. The
  independent reader rejects unsupported methods. The separate
  `--all-inputs` mode below covers chains, direct min/max and arithmetic trees with exact laws or a reference.

With `--from-source`, [rebuildFiles](../proof/OperaSourceBuild.lean)
translates the reviewed SATOR compiler once in Lean, runs its `compile`
entry on its own source, then invokes the same methods four times on
the client program. The generated compiler and application files are
private candidates. The joint verifier independently decodes the new
compiler and checks all five files before publication.

[Reconstruction theorems](../proof/OperaReproducible.lean) cover both
ways of building. For fixed compiler and client text, entry, family and
RTL library, any accepted tuple of compiler, Wasm, ELF, PTX and Verilog
bytes equals the result of `rebuildFiles`. Scalar acceptance includes
the proof of the returned laws. Contracts and observations can prevent
acceptance. They cannot select a different tuple. In particular, a
successful F64 observation and a successful universal review for the
same configuration must agree byte for byte. This says nothing about
termination or success on arbitrary inputs.

For builds using an existing compiler, [candidate_sound](../proof/OperaCandidate.lean) checks
the portable module against the reviewed compiler before running its
decoded instructions. It proves the private bytes preserve each compiler
result plus the supplied suffix, which is empty except for the F64 RTL
library. The [emitter](../verifier/PortableEmit.lean) cannot authorize
publication. Each candidate goes back through the same joint review,
including self-reproduction, the embedded writer transfers and exact
artifact checks. The separate writer rebuild used for single-device
reviews is outside this path.

Trust the reviewed language readers, arithmetic and target models,
compiler source assembly, law quotation and proof launcher, Lean
execution and kernel, fixed RTL files, private storage and host file I/O.
The files are published in a new directory after acceptance. Publication
does not guarantee crash atomicity or prevent subsequent replacement.
The proof excludes unrelated compiler inputs, native OS startup and I/O,
GPU drivers, assembly of PTX, HDL synthesis and physical hardware.
[Substitution tests](../tools/check_joint_contracts.py) use synthetic
changes to each input. [Build tests](../tools/check_joint_build.py)
compare outputs with Node and require rejection before publication.

## Universal binary64 arithmetic translations

Use `--all-inputs` for an entry with two distinct F64 parameters and an
F64 result. Write the parameters as `x` and `y` in declaration order.
Without a contract or reference, use a single return. The checker recognizes `min(x, y)`,
`max(x, y)` and arithmetic chains starting with `x`. Each step can
negate the previous result, take its absolute value or square root,
or combine it with `x`, `y` or a binary64 literal on the right using
`+`, `-`, `*` or `/`. Up to 120 steps are checked. The reader separately
limits recursive parsing to depth 48 and the evaluation tree to depth 128.

For example, [chain64](../examples/chain64/main.sator) computes
`sqrt(abs((x - y) * 2.0f64))`. Its `scaled` function illustrates why
the intermediate rounding of `x * 1.0000000000000002f64` must occur
before subtracting `x`. The proof uses each operation in the source
order. It gives no permission to fuse operations or reorder additions.

```sh
export SATOR_LEAN="$(elan which lean)"
src=examples/chain64/main.sator
python3 tools/compile_sator.py "$src" --binary64 --all-inputs --from-source --all-targets -o chain
target/debug/tenet verify "$src" --binary64 --all-inputs --unified-wasm chain/portable.wasm \
  --wasm chain/app.wasm --all-targets chain/app.elf chain/app.ptx chain/app.v
```

For a single output, select one export per module from the
[arithmetic](../examples/arithmetic64/main.sator) or
[extrema](../examples/extrema64/main.sator) examples.

```sh
export SATOR_LEAN="$(elan which lean)"
src=examples/arithmetic64/main.sator
python3 tools/compile_sator.py "$src" --entry product --binary64 --all-inputs -o product.wasm
target/debug/tenet verify "$src" --entry product --binary64 --all-inputs --wasm product.wasm
python3 tools/verify.py "$src" --entry product --binary64 --all-inputs --wasm product.wasm
```

Supply one additional artifact with `--elf`, `--ptx` or `--verilog`.
The intermediate Wasm is mandatory when verifying a supplied file.
For checked compilation, OPERA produces the intermediate in a private
directory and writes the requested artifact only after acceptance.
To include the portable compiler in the review, build
[portable.wasm](../opera/README.md#portable-compiler-with-device-writers)
and pass all three device outputs in ELF, PTX, Verilog order.

```sh
for target in elf ptx verilog; do
  python3 tools/compile_sator.py "$src" --entry product --binary64 --all-inputs \
    "--$target" -o "product.$target"
done
target/debug/tenet verify "$src" --entry product --binary64 --all-inputs \
  --unified-wasm portable.wasm --wasm product.wasm \
  --all-targets product.elf product.ptx product.verilog
python3 tools/verify.py "$src" --entry product --binary64 --all-inputs \
  --unified-wasm portable.wasm --wasm product.wasm \
  --all-targets product.elf product.ptx product.verilog
```

[Primitive.sound](../proof/FloatPrimitive.lean) checks the source entry,
the complete canonical bytes, the decoded signature, locals and exact
arithmetic and normalization instructions. For every pair of 64-bit
patterns it relates the ordinary source evaluator to the ordinary
decoded Wasm machine with canonical NaN observation at return.

[Chain.recognize_sound](../proof/FloatChain.lean) proves that reconstructing
the accepted steps returns the exact parsed expression. The
[source proof](../proof/FloatChainEval.lean) accounts for recursion
depth and work budget. The [Wasm proof](../proof/FloatChainWasm.lean)
runs the steps in the opposite order to the outermost-first tree walk.
The device proofs carry the accumulator on the stack for x86 and ROM,
and in register zero for PTX. The [chain tests](../tools/check_chain64.py)
replace an internal literal, then substitute both the whole valid
compilation and each different file individually.

Each device check uses the same operation sequence as the source
and Wasm check. The following results apply to the selected entry.

* [PTX](../proof/FloatPtxPrimitive.lean) reconstructs the register
  schedule from the Wasm and checks the complete text. For a logical
  batch of size `n`, lane `i < n` reads columns at `i` and `n + i`.
  Other lanes preserve their output. The [tests](../tools/check_ptx_all_inputs.py)
  change the stride, bounds, arithmetic and an unselected method.
* [Verilog](../proof/FloatCircuitPrimitive.lean) checks the entire wrapper
  and reviewer-supplied RTL library. The theorem runs the flat ROM from
  the decoded entry and checks the header, jump, stack and return.
  [Icarus tests](../tools/check_rom_all_inputs.py) separately simulate
  synthetic inputs on the generated RTL.
* [ELF](../proof/FloatX86Primitive.lean) requires the complete canonical
  executable and decodes the actual x86-64 groups, entry, argument
  mask and local offsets. Both the grouped instruction model and the
  flat program must give the Wasm result. The [Linux tests](../tools/check_elf_all_inputs.py)
  execute trusted generated fixtures and submit mutations only as data.

[Portable.all_inputs](../proof/OperaAllInputs.lean) combines these
three accepted reviews with the four executions of a single portable
OPERA module. Its hypotheses share the source, entry, seed, intermediate
and target bytes. With `--all-targets`, [Portable.review_sound](../proof/OperaReview.lean)
establishes these hypotheses in one verdict. Lean reads each file into
memory once, checks the supplied Verilog suffix against its own RTL
library and replays the portable compiler on the wrapper alone. The
compact compiler cannot supply these traces. The guarantee is about
the bytes read, and does not protect paths from later replacement.
The [joint test](../tools/check_joint_all_inputs.py) mixes outputs and
substitutes a complete valid compilation of a different synthetic program.

All four models use [Soft64](../proof/Soft64.lean). IEEE conformance of
Soft64, external Wasm engines, the OS loader and argument parsing, PTX
assembly and hardware, RTL timing, arithmetic unit implementation,
synthesis and routing remain outside the theorem. It does not certify
other entry points, the compiler on arbitrary programs or general F64 laws.

The [execution test](../tools/check_all_inputs.py) compares synthetic
boundary and random inputs in Node with host arithmetic.
[Extrema.run](../proof/FloatExtrema.lean) checks the comparison and
selection instructions for min and max. If exactly one operand is NaN,
the other wins. A tie retains the left operand, including the sign of
zero. Two NaNs yield a canonical NaN on return. The
[extrema test](../tools/check_extrema.py) changes a comparison in a
synthetic module, runs it to observe the changed sign and requires
the independent verifier to reject it.

Universal mode excludes result observations, helper calls, nested min/max,
branches and recursion. Without an exact law or reference it also rejects
local bindings, reversed inputs and computed right operands.
The invocation checker below supports more source forms for one call.

### Proving an exact F64 contract for all inputs

For a single source file, pass `--contract` with
`--binary64 --all-inputs`. The [example law](../examples/formula64/spec.sator)
specifies the ordered arithmetic of the selected entry.

```sator
law exact_product(a: F64, b: F64)
  expected = (a + b) * (a - b)
  actual = main(a, b)
  bits_lo(actual) == bits_lo(expected) && bits_hi(actual) == bits_hi(expected)
end
```

```sh
export SATOR_LEAN="$(elan which lean)"
src=examples/formula64/main.sator
spec=examples/formula64/spec.sator
python3 tools/compile_sator.py "$src" --binary64 --all-inputs --contract "$spec" \
  --from-source --all-targets -o exact
target/debug/tenet verify "$src" --binary64 --all-inputs --contract "$spec" \
  --unified-wasm exact/portable.wasm --wasm exact/app.wasm \
  --all-targets exact/app.elf exact/app.ptx exact/app.v
```

For direct review, keep the intermediate Wasm and optionally select one
of `--elf`, `--ptx` or `--verilog`. The [direct theorem](../proof/FloatLawTarget.lean)
uses that same Wasm to relate the checked source and laws to the selected
device model. Add `--unified-wasm` to replay the compiler as well.

```sh
target/debug/tenet verify "$src" --binary64 --all-inputs --contract "$spec" \
  --wasm exact/app.wasm --elf exact/app.elf
python3 tools/verify.py "$src" --binary64 --all-inputs --contract "$spec" \
  --wasm exact/app.wasm --verilog exact/app.v
```

Use two distinct F64 parameters. Bind the expected expression first,
then call the selected entry with both parameters in order. Compare
both 32-bit words as shown, low first. Names may differ. The expected
expression follows the arithmetic tree rules below. Comparing the
published bits distinguishes signed zeros and treats every NaN payload
as the canonical NaN. Floating-point `==` alone would conflate the
zeros and fail on NaN. Other predicates, altered operand order, helper
calls, extra statements and partial word checks are rejected.

Every contract file must contain at least one law. All supplied laws
must pass. Joint review can also include `--reference` to require both checks.
The reference and contracts are read by the verifier only. Keep them
under independent review. The verdict reports the total law count.

[law_run](../proof/FloatLaw.lean) proves the result of evaluating the
actual law, including the call, both comparisons and the interpreter
budgets. [certify_sound](../proof/FloatLawCheck.lean) checks the selected
declaration and all parsed laws. [law_results](../proof/OperaLaws64.lean)
relates every input pair to the same observed value on all four models
and every matching active PTX lane. [rebuild_laws](../proof/OperaReproducible.lean)
fixes the bytes independently of the laws. The trusted reader, arithmetic
model and execution limits above still apply. These rules cover exact
arithmetic specifications only. General F64 propositions and recursive
programs still require invocation checks within the supported subset.

### Reusing immutable F64 locals

The [local example](../examples/locals64/main.sator) computes a difference
once, adds it to itself, and reuses both values. The
[contract](../examples/locals64/spec.sator) and
[reference](../examples/locals64/reference.sator) spell out the full expression.

```sh
export SATOR_LEAN="$(elan which lean)"
src=examples/locals64/main.sator
law=examples/locals64/spec.sator
ref=examples/locals64/reference.sator
python3 tools/compile_sator.py "$src" --binary64 --all-inputs --contract "$law" \
  --reference "$ref" --all-targets --from-source -o locals64
target/debug/tenet verify "$src" --binary64 --all-inputs --contract "$law" \
  --reference "$ref" --unified-wasm locals64/portable.wasm --wasm locals64/app.wasm \
  --all-targets locals64/app.elf locals64/app.ptx locals64/app.v
```

Direct review requires an exact contract for applications with locals.
Joint review accepts a contract, a reference, or both. The application
and reference can use different binding names and sharing patterns.
For a contract, keep the expected value as one arithmetic expression.
Use only F64 parameters, literals, negation, `abs`, `sqrt`, `+`, `-`,
`*` and `/` in this path. A helper call, branch, min/max or unsupported
operation in a discarded binding also fails review.

[Substitution](../proof/FloatBindings.lean) tracks the interpreter cost
separately from the expanded tree. Every binding and the return must
expand to at most 120 operations. The entry may use at most 50,000
evaluation steps. The [Wasm checker](../proof/FloatSlots.lean) independently
recovers the tree from at most 512 arithmetic, load and store instructions
before the fixed output sequence. It accepts at most 95 extra F64 slots.
Stores consume a single result and initialize a fresh slot. Reads require
an input or an initialized value. The checker also requires exact Wasm
bytes rebuilt from the original source, including unused bindings.

[Wasm execution](../proof/FloatSlotWasm.lean), the
[ELF and ROM proofs](../proof/FloatSlotImages.lean) and
[PTX lane execution](../proof/FloatSlotPtx.lean) use the same decoded
operations. The PTX proof bounds the live stack at 256 registers.
[reviewSlots_sound](../proof/OperaSlotLaws.lean) connects the entry,
every law, the optional reference and the four models for every pair
of F64 inputs. [reviewSlotReference_sound](../proof/OperaSlotReference.lean)
covers a reference alone. [Rebuilding](../proof/OperaReproducible.lean)
fixes the bytes from the reviewed compiler source, application, entry
and RTL library. These theorems share the model and host assumptions
above. [Adversarial tests](../tools/check_locals64.py) also run synthetic
inputs through external engines and check a different valid compilation
against the original specification.

### Checking against an independent F64 kernel

For a joint review, give TENET a second file containing exactly one
two-argument F64 kernel with the same entry name. The reference is
reviewer input. OPERA only receives the application source.

```sh
export SATOR_LEAN="$(elan which lean)"
src=examples/formula64/main.sator
ref=examples/formula64/reference.sator
python3 tools/compile_sator.py "$src" --binary64 --all-inputs --reference "$ref" \
  --from-source --all-targets -o formula
target/debug/tenet verify "$src" --binary64 --all-inputs --reference "$ref" \
  --unified-wasm formula/portable.wasm --wasm formula/app.wasm \
  --all-targets formula/app.elf formula/app.ptx formula/app.v
```

The [application](../examples/formula64/main.sator) computes
`(x + y) * (x - y)`. The [reference](../examples/formula64/reference.sator)
uses `a` and `b`. Parameters are compared by position and literals by their
parsed binary64 bits. Both operands of `+`, `-`, `*` and `/` may be
expressions. Either parameter or a literal can occur anywhere. Negation,
`abs` and `sqrt` can wrap a subtree. The 120-operation limit applies to
the whole tree, with at most 241 node visits and the same parser bounds
as above. The two direct min/max forms remain available. An algebraic
identity with a different evaluation order fails this structural check.

[reference_results](../proof/OperaReference.lean) proves that for every
pair of F64 bit patterns the observed reference result equals the results
of the decoded Wasm, x86 groups, PTX register program and circuit ROM.
[reviewReference_sound](../proof/OperaReference.lean) also supplies the
source correspondence, compiler replay and batch lane guarantees.
The [source proof](../proof/FloatFormula.lean) counts each subtree.
[Wasm](../proof/FloatFormulaWasm.lean) preserves the incoming stack and
[PTX](../proof/FloatFormulaPtx.lean) preserves lower registers. The
[x86 and ROM proof](../proof/FloatFormulaStack.lean) accounts for the
1024-word stack and applies separately checked instruction rules.

[reference_independent](../proof/OperaReproducible.lean) proves that
two accepted references for the same reviewed compiler, application,
entry and library yield identical compiler and output bytes.

The reviewer must select and protect the reference. Reusing the source
as its own reference only checks translation. A matching pair of faulty
specifications can pass. The same trusted reader, Soft64 and device-model
limits apply. The [reference tests](../tools/check_reference64.py)
substitute a complete valid compilation, change the specification alone,
swap individual files and reject an unsupported call.

## Binary64 kernels

Use this separate protocol to check one call. Supply the original files,
entry, arguments and result independently of the evidence directory.

```sh
src=examples/checked64/tree.sator
law=examples/checked64/spec.sator
dir=$(mktemp -d)/bundle
target/debug/tenet evidence "$src" --binary64 --contract "$law" -o "$dir"
target/debug/tenet verify "$src" --binary64 --contract "$law" --evidence "$dir" --result 33153 -- 257 1.0000000000000002
python3 tools/verify.py "$src" --binary64 --contract "$law" --evidence "$dir" --result 33153 --arg 257 --arg 1.0000000000000002
ROTAS_THREADS=4 target/debug/sator run "$src" --check-f64 --contract "$law" -- 257 1.0000000000000002
```

The [reader](../proof/FloatSource.lean) accepts immutable `kernel def`
functions over F64, U32 and Bool, local bindings, terminal two-way branches,
calls and bounded recursion. Use `1.25f64`, `1.25_f64` or `F64(1.25)`.
The [interpreter](../proof/FloatEval.lean) includes arithmetic,
comparisons, short-circuit logic, select, min, max, abs, sqrt, conversions
and word splitting and joining. The [integer model](binary64.md) preserves
signed zero and normalizes observed NaNs. F32, buffers, dependent types,
loops, assignments to existing bindings, explicit parallel operators and
tensors are outside this protocol. A run exceeding 128 nested calls, 128
expression levels during evaluation or 100,000 evaluation steps per entry
or law fails. Reader limits can reject programs sooner.

### Binary64 decimal literals

The [source reader](../proof/FloatSource.lean) parses contiguous digits
on both sides of the point. It requires the suffix unless the literal
is the direct argument of `F64`, optionally preceded by a minus. The
unsigned decimal including the point is limited to 1200 bytes. A leading
minus is a separate operation, preserving negative zero. Source literals
cannot use the exponent, infinity or NaN syntax allowed for CLI observations.

For significand `n` and `k` fractional digits the exact value in least
subnormal units is `n * 2^1074 / 10^k`. Lean uses natural numbers until
the final rounding. The following proofs relate the source reader to
the arithmetic used in [OPERA](../opera/float.sator).

* [literal](../proof/FloatDecimal.lean) relates rounding to nearest with
  ties to even to the guard bit, sticky bit, low-word increment, carry
  and rejection when the rounded value would be infinite.
* [literal_digits](../proof/FloatDigits.lean) derives these bits by
  doubling the fractional remainder and dropping low bits one at a time.
* [literal_passes](../proof/FloatDigitPass.lean) proves agreement for
  decimal digit lists representing the parsed fraction. Each doubling
  preserves the number of decimal places. `half_step` separately proves
  the quotient and remainder of the whole-number digit pass.

The model expands all 1074 fractional positions before discarding bits.
The SATOR code stops early once it has enough information. The proof
does not establish that optimization, the scanner or the mutable scratch
array implements the model for every possible file. Universal review
checks the actual compiled constants against the independently parsed
expression for each supported entry. Physical devices remain outside
the execution model.

The [example](../examples/decimal64/main.sator) uses both direct and
suffixed literals. Its [law](../examples/decimal64/spec.sator) spells
the constants separately. With both inputs equal to one the result is
`2^-52`. Passing through F32 first would give zero.

```sh
python3 tools/compile_sator.py examples/decimal64/main.sator --binary64 --all-inputs \
  --contract examples/decimal64/spec.sator --from-source --all-targets -o decimal
target/debug/tenet verify examples/decimal64/main.sator --binary64 --all-inputs \
  --contract examples/decimal64/spec.sator --unified-wasm decimal/portable.wasm \
  --wasm decimal/app.wasm --all-targets decimal/app.elf decimal/app.ptx decimal/app.v
```

### Invocation evidence

Contracts are optional separate `law` files. Each law takes the entry's
parameter types in order. Its final expression is a Bool in the same
kernel grammar. Include a call to the entry to constrain its result.
A successful review with zero laws makes no contract claim.

The directory holds exactly four regular UTF-8 files of at most 4 MiB each.
`sources` and `contracts` frame each original as a decimal byte count, LF
and the exact contents. `source.ir` is the typed tree of all functions,
including the selected entry name. `module.rs` is the actual CPU translation
unit. Lean [reconstructs](../proof/FloatArtifact.lean) both texts from the
original files, including recursive fork/join sites, using the reviewer's
own ROTAS prelude. Both verification commands treat every file as data.
Neither imports a proof nor executes a bundle.

[accepted_sound](../proof/FloatVerdict.lean) proves that acceptance implies
successful independent reading, matching snapshots, tree and Rust text,
evaluation to the observed value after decoding, and a true result for
each supplied law on the same arguments. The checked runner preflights
the translation and laws, compiles the matched Rust text locally and
withholds output until the observation passes. Keep the original files
stable. Trust the reader, numeric model, Rust template and runtime prelude,
Lean and the I/O boundary described above. The integrated runner also
relies on project resolution, rustc and the local execution environment.
Use the standalone Python launcher from a reviewed checkout to avoid
relying on the producer executable. The theorem gives no universal law,
termination guarantee for other inputs, native machine-code equivalence
or hardware execution guarantee. This mode is separate from `--verified`.

### Checking a binary64 Wasm file

With `--binary64 --wasm FILE`, the [standalone reviewer](../tools/verify.py)
can check the output of [OPERA in SATOR](../opera/README.md) without a
Rust executable, runtime source, or evidence directory. Supply the original
source, contract, arguments and observed result. The reviewer reads the
file as bounded data. `Web.direct_sound` ties the reconstructed program,
entry, inputs and exact bytes to the independently evaluated value and
the truth of every supplied clause on those inputs.

```sh
python3 tools/verify.py "$src" --binary64 --wasm tree.wasm --contract "$law" --result 33153 --arg 257 --arg 1.0000000000000002
target/debug/tenet verify "$src" --binary64 --wasm tree.wasm --contract "$law" --result 33153 -- 257 1.0000000000000002
```

With an evidence directory, Lean additionally checks the original source
snapshot, contract snapshot, serialized tree and Rust text. A supplied
bundle must pass all these checks. Keep the Wasm file outside that
directory. Omitting `--wasm` selects the existing Rust observation path.

```sh
target/debug/sator build "$src" --target wasm -o "$dir.wasm"
target/debug/tenet verify "$src" --binary64 --wasm "$dir.wasm" --contract "$law" --evidence "$dir" --result 33153 -- 257 1.0000000000000002
python3 tools/verify.py "$src" --binary64 --wasm "$dir.wasm" --contract "$law" --evidence "$dir" --result 33153 --arg 257 --arg 1.0000000000000002
```

[FloatWasm.lean](../proof/FloatWasm.lean) reconstructs the header, types,
function indices, single export and bodies, including parameter guards,
locals, recursive calls, lazy branches and canonical NaNs. The reviewer
accepts a regular file up to 1 MiB. The module uses i32 for U32 and Bool
and f64 for F64. A Bool other than 0 or 1 traps. It has no imports.
Floating-point remainder is rejected before writing the file.

After exact byte matching, [FloatMachine.lean](../proof/FloatMachine.lean)
decodes the supplied file and executes it on the requested inputs. It
reads the export, signatures, local types, branch structure, instructions
and constants from the bytes. It shares the integer arithmetic library
with the source evaluator. A trap, unsupported instruction, missing result
or disagreement rejects the invocation. The decoder accepts only the
closed OPERA subset, with at most 8192 functions, 1000 arguments and 50000
slots per function. It bounds block decoding at 256 levels. Execution
has 512 levels for calls and branches and two million instructions.
Exhaustion rejects the check.

`Machine.run_sound` proves that successful standalone review gives the
same result in the decoded machine, the source evaluator and the supplied
observation, with every law true on this input. `Machine.bundle_direct`
connects the full evidence verdict to the same proof. These statements
depend on the trusted driver enforcing all premises, including execution.
[Opcode proofs](../proof/FloatMachineOps.lean) cover floating arithmetic,
comparisons, sqrt, abs and conversions for arbitrary operands.
[FloatSelect.lean](../proof/FloatSelect.lean) proves the encoded scratch
local and select sequences for NaN publication and min/max against the
integer model, including ties between oppositely signed zeros.

The execution theorem is invocation-specific. A general proof for all
inputs of an arbitrary recursive module and correctness of real engines
remain open. The [execution suite](../tools/check_float_wasm.py) runs
trusted examples and synthetic programs in Node and on the CPU, then
checks both against Lean. It also substitutes a different valid binary
with the same output on one input. The [isolated test](../tools/check_direct64.py)
rebuilds the compiler and checks its output with an empty PATH after
creating the initial compiler.

### U32 shifts in binary64 kernels

[FloatShift.lean](../proof/FloatShift.lean) relates the source word
operation to the Wasm opcode and stack step, the decoded x86 integer
group, the PTX lane operation and one ROM instruction. For every pair of
U32 operands, the low five bits of the count determine the shift.
`masked_text` fixes the register conversions, mask and PTX spelling.
`masked_lane` shows that masking before a clamping shift agrees with the
lane model. The `rotation` theorem proves the word identity used by
[the example](../examples/shifts64/main.sator) for every low word, high
word and count, including wrapped subtraction.

These lemmas concern individual operations and a word expression. The
full mixed F64/U32 program and contract still require a concrete invocation.
The PTX assembler, driver, physical processors and FPGA toolchain remain
outside the proof. The reviewer trusts its own Verilog library. It checks
the emitted text and executes the ROM model without executing supplied code.

`python3 tools/check_shift64.py target/debug/tenet` on x86-64 Linux
rebuilds OPERA twice, compares the Wasm to Rust's output, runs synthetic
vectors on Wasm and ELF, simulates RTL and synthesized iCE40 cells, and
checks independent mutations. With count 32, an alternate program passes
the same law on the same input. TENET must reject even its valid evidence
when paired with the original source. The PTX simulator separately checks
that removing the mask changes results.

### Checking binary64 Linux executables

Use [the checked builder](../opera/README.md#binary64-linux-x86-64) or
`tenet verify source.sator --binary64 --elf FILE --result VALUE -- INPUTS...`.
Supply contracts with `--contract`. The reviewer accepts a regular file up
to 1 MiB. It independently derives a closed Wasm from the source, checks
any supplied `--wasm` file against it, decodes the module and checks the
reported result and all supplied laws for the given arguments. The direct
protocol accepts neither an evidence directory nor a proof script.

[Native.sound](../proof/FloatElf.lean) requires the exact header, startup,
every code block, padding and EOF. The flat program decoded from Wasm must
evaluate to the same bits as the source and the decoded Wasm. An additional
[decoder](../proof/FloatX86.lean) reads the ELF itself without source, Wasm
or a compiler schedule. It extracts the entry pointer, word mask,
displacements, constants, condition codes and arithmetic operations. Its
execution on raw arguments must agree as well. It groups fixed sequences
into operations and assumes their canonical shape, so it must run together
with the exact file check. It is unsuitable for general x86 executables.
[FloatX86Ops](../proof/FloatX86Ops.lean) proves agreement for the encoded
six F64 comparisons and four binary arithmetic sequences for all operand
bits in the grouped model, including unordered comparisons.

[OperaPipeline.native_application](../proof/OperaApplication.lean) joins the
two executed SATOR stages to acceptance. The caller must pass the same
source bytes, laws, invocation and artifacts across the I/O boundary.
[standalone_targets](../proof/FloatAgreement.lean) relates independently
accepted Linux, PTX and Verilog artifacts for a common request. The three
intermediate modules are identical. ELF and Verilog encode the same flat
program. The source, Wasm, decoded CPU groups, PTX register and ROM models
agree on this input.

The binary64 Wasm subset applies, with a 128 KiB intermediate, at most
256 functions, 64 arguments per function, 4 to 255 local slots per
function including scratch space, and at most 16378 fixed 64-byte blocks.
[FloatX86Layout](../proof/FloatX86Layout.lean) proves a total size of
384 bytes plus 64 per block, bounded by 1 MiB for every successful encoding.
It also proves that reading the four displacement bytes recovers the
intended block index for in-range relative targets, including backward jumps.
The runtime checks 1024 data slots, 63 nested calls and 2000000 executed
blocks. Other compiler, source and replay budgets can reject inputs earlier.

Trust remains in the source specification, Soft64 operations, instruction
group semantics, ABI, Linux startup and I/O, Lean, the launcher and the
identity of the reviewed and executed file. The model begins with decoded
numeric arguments and ends at the outer return. The proof does not cover
individual x86 instructions, real SSE2 behavior, OS execution, termination
or other invocations. The [Linux tests](../tools/check_elf64.py) execute
trusted fixtures, compare synthetic boundary cases against host arithmetic
and require rejection of altered files and valid code for the wrong source.
A separate Lean-only test changes an addition to subtraction and checks the
decoded result without the file equality gate.

### Checking binary64 PTX

Use [OPERA's PTX commands](../opera/README.md#binary64-ptx) for pure
U32, Bool and F64 kernels. `--binary64 --ptx FILE` requires a concrete
observation. The only compiler artifacts consumed by this verdict are
PTX bytes and, optionally, the intermediate Wasm bytes. The reviewer
reads the original source and contracts itself. It accepts no generated
Lean code, device instructions to execute, or additional evidence bundle.
It checks every byte, including unexecuted branches and the launch wrapper.

1. [FloatPtx](../proof/FloatPtx.lean) decodes the independently checked
   Wasm into a register schedule. It tracks stack height and assigns call
   arguments, result slots and branch labels. The register evaluator uses
   raw 64-bit cells and shares Soft64 arithmetic with the source and Wasm
   models. [Operation lemmas](../proof/FloatPtxOps.lean) establish agreement
   with the Wasm model for arbitrary appropriately typed operands.
2. [Gpu.sound](../proof/FloatPtxFile.lean) relates the exact canonical PTX
   text to that schedule, the source, Wasm bytes, both executions, supplied
   result and truth of all supplied laws on this input.
   [OperaPipeline.gpu_application](../proof/OperaApplication.lean) also
   connects execution of the SATOR reader and writer to the same intermediate
   when compiling directly from source.
3. [Gpu.batch](../proof/FloatPtxBatch.lean) composes verdicts for a logical
   batch. Every active lane needs its own accepted input for the same
   program, contracts, Wasm and PTX. Inactive lanes keep their old outputs.
   One accepted example gives no guarantee for a different input.

[FloatSource.agreement](../proof/FloatAgreement.lean) combines two
independent reviews for the same request. The first uses Rust evidence
and the Rust-produced Wasm file. The second uses SATOR PTX and its own
Wasm intermediate. The theorem derives equality of the candidates and
the two modules, checks the Rust source and IR, and relates both reported
observations to the same modeled answer. This does not validate native
machine code. For example, after building `tree.ptx` as above, run these
commands from the project root with fresh output paths.

```sh
src=examples/checked64/tree.sator
law=examples/checked64/spec.sator
target/debug/tenet evidence "$src" --binary64 --contract "$law" -o cpu
target/debug/opera build "$src" --target wasm -o rust.wasm
node tools/opera.mjs compiler.wasm "$src" --binary64 -o sator.wasm
target/debug/tenet verify "$src" --binary64 --contract "$law" --evidence cpu --wasm rust.wasm --result 33153 -- 257 1.0000000000000002
target/debug/tenet verify "$src" --binary64 --contract "$law" --ptx tree.ptx --wasm sator.wasm --result 33153.0 -- 257 1.0000000000000002
```

Launch `st_<entry>(inputs: u64, outputs: u64, count: u32)` with a
one-dimensional grid. Supply distinct, aligned buffers large enough
for the batch. Input argument j of lane k starts at byte offset
`8 * (j * count + k)`. Its output starts at `8 * k`. Use binary64 bits
or a zero-extended U32 or Bool (0 or 1). The layout lemmas establish
distinct cells and bounds for relative offsets. The caller must provide
valid base addresses, a non-wrapping range and enough threads and stack.

The PTX path limits intermediate bytes to 131072, entry names to 128
bytes, functions to 256, parameters to 64 per function, declared locals
to 1024 per function, stack slots to 256 and PTX to 1 MiB. The writer
can reject earlier on size or fuel. The register model allows two million
steps and 512 levels of calls and branches. Unsupported instructions,
exhaustion, traps and any disagreement reject the invocation.

Trust the reviewed source semantics, Soft64, schedule, printer and launch
model, Lean and the driver enforcing the premises and file limits. The
theorems do not derive instruction semantics from the PTX ISA or cover
assembly, cubin bytes, driver behavior, actual device execution, allocation,
timing or stack capacity. The [CI test](../tools/check_ptx64.py) checks
Wasm in Node and PTX in the Lean model. It injects a synthetic compiler
fault in an isolated copy and requires rejection before output creation.
A separate [test simulator](../tools/simulate_ptx64.mjs) interprets the
printed PTX instructions for synthetic batches and compares output bits
with Wasm in Node. It exercises loads, stores, calls, predicates, masked
threads, empty batches and traps. It models a small instruction subset
with JavaScript arithmetic and plays no role in the verdict. The [raw
writer tests](../tools/check_ptx64_input.mjs) also compare all 256 possible
fifth bytes of a synthetic i32 constant with Wasm validation.

### Checking binary64 Verilog

[Build and review a circuit](../opera/README.md#binary64-verilog) using the
same pure source subset as binary64 Wasm. Supply the original source,
contracts, arguments, expected observation, Verilog and optionally Wasm.
The reviewer regenerates the Wasm in either case. No compiler-supplied
Lean, testbench, RTL library or proof script is executed by the reviewer.

[FloatCircuit](../proof/FloatCircuit.lean) decodes the module and lowers
nested branches to absolute jumps. The first ROM words give each function's
arity, local count and start address. Each remaining 72-bit instruction has
an 8-bit opcode and a 64-bit operand. The machine models a single stack of
arguments, zeroed locals and temporaries. A return restores the caller's
frame and replaces the arguments with one result. The arithmetic model is
shared with the register machine. The model counts instructions, not cycles.

* [Circuit.sound](../proof/FloatCircuitFile.lean) connects the source, laws,
  Wasm bytes, reported result and ROM execution for this invocation. It checks
  the exact wrapper and every byte of the two trusted hardware files.
* [OperaPipeline.circuit_application](../proof/OperaApplication.lean) proves
  that the two SATOR stages ran with the same intermediate and that the
  writer produced precisely the reviewed wrapper before library attachment.
* [FloatSource.four_targets](../proof/FloatAgreement.lean) combines separate
  Rust evidence, PTX and Verilog verdicts for the same request. It derives
  equality of the three intermediate modules and of the observed values in
  the CPU report, Wasm, PTX register and circuit instruction models.

The SATOR writer limits Wasm to 131072 bytes, functions to 256, parameters
to 64 and declared locals to 255 per function. It rejects unsupported
instructions, excessive stack use and images over 20000 ROM words.
The complete reviewed Verilog is limited to 1 MiB. Execution permits 1024
data words, 63 nested calls beyond the entry and two million instruction
fetches. An exhausted resource, division by zero on words or an invalid
Boolean rejects the invocation. Binary64 remainder is unsupported.

[Round.registers](../proof/FloatCircuitRound.lean) proves that any number
of the modeled 57-bit right shifts with a sticky bit, followed by the 54-bit
rounder, rounds once to nearest with ties to even at the resulting scale.
The carry bit above the significand must already be clear when rounding.
This is a proof about the bit-vector expressions for those stages.

The review trusts the source model, Soft64, ROM semantics, canonical printer,
the reviewed Verilog implementations, Lean and the file and process drivers.
The theorem does not establish cycle-level equivalence of the handwritten
Verilog, a general IEEE 754 implementation proof, equivalence after synthesis
or the behavior of a particular bitstream, board, clock or pin assignment.
[Arithmetic tests](../tools/check_fpu64.py) compare synthetic vectors with
the host oracle. [Circuit tests](../tools/check_rtl64.py) simulate generated
RTL and iCE40 cells. They also check that the reviewer rejects altered ROM
instructions, arithmetic, memory bounds, parameter masks and trailing data.

The [routing test](../tools/check_rtl64_route.py) first builds the checked
recursive example. It runs Yosys, targets iCE40 HX8K CT256 with nextpnr
at a 5 MHz constraint and requires an exact pack/unpack/repack round trip.
IceStorm reconstructs the logic and physical I/O ports from the unpacked
image. The test joins each top-level bit to its SB_IO cell by net ID in
the nextpnr placement JSON. It checks all 139 physical sites, directions
and port widths against the recovered interface before wiring the
testbench. Internal net names and placement logic are not used for simulation.
It simulates that circuit with Icarus and requires 33153 for the documented
input. Automatic pins are for simulation only. The test discards the image
and never programs a board. No physical clock rate is measured.

With Python, Lean, Yosys and Icarus installed locally, use a Debian
container for nextpnr and IceStorm as in CI.

```sh
docker pull python:3.12-slim
python3 tools/check_rtl64_route.py --linux-container python:3.12-slim
```

Omit `--linux-container` when nextpnr-ice40, IceStorm and its chip database
are installed on the host.

## Regression checks

```sh
python3 tools/check_verdict.py target/debug/tenet
python3 tools/check_float_verdict.py target/debug/tenet
python3 tools/check_float_wasm.py target/debug/tenet
python3 tools/check_direct64.py target/debug/tenet
python3 tools/check_kernel_invocation.py target/debug/tenet
python3 tools/check_elf64.py target/debug/tenet
python3 tools/check_ptx64.py target/debug/tenet
python3 tools/check_fpu64.py
python3 tools/check_rtl64.py target/debug/tenet
python3 tools/check_observation.py target/debug/tenet
python3 tools/check_execution.py target/debug/tenet
python3 tools/proofs.py --core
```

The [adversarial suite](../tools/check_verdict.py) uses synthetic fixtures
and repository examples. It checks two valid programs against the same
contract, swaps their evidence, forges the source snapshot, then rebinds the
proof to force a semantic comparison. It also changes each artifact, each IR,
the original source, contract and proof separately, and tests unsupported
features. The CI verification job runs these commands.

The [execution test](../tools/check_execution.py) builds two fresh bundles
for the ripple adder. One uses register allocation and the other uses
the stack emitter. After a successful independent verdict, it checks the
actual ELF executable, linked ELF object, compiled C, WebAssembly and RTL
simulation from that same bundle on all 512 combinations of narrow inputs.
The CI command requires Linux x86-64, Python 3, Node, a C compiler and
Icarus Verilog. Cross-host runs can use `--linux-container python:3.12-slim`
with a local Docker image supporting x86-64 execution and Zig installed
on the host. The execution test runs code and is intended for the trusted
repository example. A reviewer checking untrusted evidence should use
`tools/verify.py` alone.
