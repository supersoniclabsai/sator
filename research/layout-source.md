# From a scalar definition to cell RTL inside SATOR

Run the [self-hosted scanner](../opera/compiler.sator) and
[linked scalar reader](../opera/scalar.sator) directly on the supplied
[cell definitions](../examples/tensor_engine/cells.sator). The request names
`match4` or `merge` and contains the actual source bytes. OPERA checks each
declaration, expands calls and lowers the selected entry to scalar MIR. The
layout program can keep both RTL modules in memory.

The standalone Verilog and text writers export `compile` and `put`, names
also used by the bootstrap compiler. The application uses its own prefixed
[cell writer](../examples/tensor_engine/source.sator) with the same
[Verilog spelling](../opera/verilog.sator) and [type rules](../opera/text.sator).
The existing OPERA modules and their entry points stay unchanged.

```sh
sator build examples/tensor_engine/source.sator opera/compiler.sator opera/scalar.sator --entry cellSource -o cell
./cell --bytes -o match4.v examples/tensor_engine/cells.sator 1
./cell --bytes -o merge.v examples/tensor_engine/cells.sator 0
```

## Interface

Use two word inputs and one word output. Narrow source integers have already
been lowered to masks. Validate the label, record count, exact buffer length,
parameter kinds and result ID before emission. Each four-word instruction
must have valid unused fields and refer only to earlier values. A condition
is one bit and its alternatives have the same type. Check all records even
when the result does not depend on them. Reject unsupported instructions,
ill-typed expressions and requests exceeding the reader's 131,072 words
or the writer's 1,008 values. Failure returns the empty array, which
[byte mode](kernel-bytes.md) rejects before creating a file.

The accepted output matches the unoptimized scalar Verilog format. Optimizing
the scalar expressions can change the wire sequence. The [row linker](layout-row.md)
parses the actual RTL and independently checks the cell truth tables before
composition. Emitting a well-typed module alone does not establish its truth table.

## Verification boundary

[LayoutSource.lean](../proof/LayoutSource.lean) checks binary and selection
type decisions against [Core](../proof/Core.lean), bounds record addressing
and establishes space for the fixed interface and the longest wire declarations.
[TextBytes.rtl_checked](../proof/TextBytes.lean) relates the typed wire model to
combinational evaluation under its context and typing premises.
[LayoutLogic](../proof/LayoutLogic.lean) and [LayoutRow](../proof/LayoutRow.lean)
describe bit lowering and the composition of cells satisfying their contracts.
These results do not verify the native reader, writer, parser or compiler.
Compare emitted bytes with independent unoptimized output, run all five row
sizes and reject a changed operator, malformed input and bad record types.
