# From scalar SATOR Verilog to one-bit logic

## Input and scope

The source of truth for this subset is [the scalar Verilog emitter](../src/emit.rs) and its [typed scalar instruction set](../src/ir.rs). The two [tensor cells](../examples/tensor_engine/cells.sator) are ordinary inputs. For example, a four-bit match count still has two 32-bit ports. Its emitted body uses masking, comparisons on full words, Boolean tests and word selection. Inferring behavior from a module name or from fixed source offsets would miss precisely those operations.

Read one ASCII byte per U32 entry. Accept one unsigned, single-driver combinational module with the following grammar. Spaces, horizontal tabs, CR and LF may separate tokens. Identifiers are scanned whole. Port and wire names use canonical decimal IDs in declaration order starting at zero. Every use must reference a previous definition. Only the final output assignment may refer to the last declared wire. The optional range is the exact text `[31:0]`. Its absence denotes one bit.

```text
module st_<name>(
  (input wire [range] vN,)*
  output wire [range] out
);
(wire [range] vN; assign vN = expression;)*
assign out = vN;
endmodule

expression = 32'd<decimal> | 1'b0 | 1'b1
           | vA operator vB | vC ? vY : vN
operator   = "&" | "|" | "^" | "+" | "-" | "*" | "==" | "!=" | "<" | "<=" | ">" | ">="
```

Both operands have equal width. Arithmetic and order comparisons require unsigned words. Equality and bitwise logic also support single bits. Comparisons produce one bit. A selection requires a one-bit condition and equally sized arms. Require a matching width for every assignment. Reject overflow in decimal conversion, unknown characters, extra tokens and out-of-scope features such as comments, other ranges, procedural logic, signed values, unsized constants, X and Z. The result of `synthesize(src)` is empty on an invalid or unsupported input or a synthesis budget violation. A nonempty result always includes at least one terminal output.

## Lowering and limits

Expand the typed statements in source order to signals indexed from the least significant bit. A one-bit full adder uses two XORs, two ANDs and an OR. The same datapath adds a complemented operand with initial carry one for subtraction. Its final carry answers unsigned greater-than-or-equal. Reverse operands or invert that condition for the other order comparisons. Equality reduces all differing bits. A multiplexer takes the OR of its two gated arms. For multiplication, gate a shifted copy of the multiplicand by each multiplier bit and accumulate the low 32 bits.

Constant propagation handles identities, equal and complementary signals, double negation and annihilators. Intern primitive gates by kind and ordered input IDs, checking the complete key on collision. Traverse from output bits in reverse creation order, marking the fan-in of each live node. Forward compaction renumbers only marked nodes and places the outputs last. One pass in each direction suffices because every primitive uses only earlier IDs. Thus an input bit removed by a mask contributes no pad to placement. An unreferenced high result bit still has an output pad tied to its constant.

Use explicit resource bounds to make rejection deterministic. The source is limited to 128 KiB and 4,096 value declarations. The intermediate gate arena can hold 32,768 nodes, with a 65,536-slot table and at most 256 probes per insertion. The final netlist allows 4,096 nodes including its output pins. Widths, indices and allocation sizes fit U32. Hash arithmetic and the data path intentionally wrap. The final interface is a flat array of triples. The zero-based position of a triple is its node ID.

| Kind | Meaning | First field | Second field |
| --- | --- | --- | --- |
| 0, 1 | Constant low or high | 0 | 0 |
| 2 | Primary input | 32 × port + bit | 0 |
| 3 | NOT | source | 0 |
| 4, 5, 6 | AND, OR, XOR | source | source |
| 7 | Output pin | driver | bit within `out` |

## Verification

[LayoutLogic.lean](../proof/LayoutLogic.lean) models two-state logic. It proves the local rewrite rules, arithmetic at arbitrary width and preservation under a topological relocation whose retained nodes keep their fan-ins. The model assumes a correctly parsed, well-typed, two-state input and faithful generation of each gate. It does not certify the parser, file system, compiler or physical timings.

Replay Verilog emitted directly from both cells. Check every compact reference, output bit, live input pin and reachable node. Enumerate the 256 pairs of four-bit operands and the 4,096 pairs of six-bit operands. Compare against equal-bit counts and exact integer addition respectively. Include high input bits, non-cell module names, malformed text, width mismatches, resource limits and independent arithmetic checks. Keep this logical validation separate from placement, timing, layout and manufacturing claims.

From the project root the word stream for one cell can be produced with

```sh
sator verilog examples/tensor_engine/cells.sator --entry match4 -o match4.v
sator build examples/tensor_engine/layout/rtl.sator --entry synthesize -o synth
./synth --raw match4.v > match4.net
```

Read the binary file as little-endian U32 triples. For the two cells, each output bit has its own terminal node, including high bits driven by the same zero. The following counts come from direct synthesis of these emitted files.

| Cell | Live input bits | Constant nodes | NOT | AND | OR | XOR | Outputs | Total nodes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `match4` | 8 | 1 | 4 | 5 | 1 | 9 | 32 | 60 |
| `merge` | 12 | 1 | 0 | 11 | 5 | 11 | 32 | 72 |

## Cell replay and composed rows

Before composing a row, check terminal order, pin ranges, all live links, unused fields and strict topological order. Compare the entire 32-bit output with the expected value on every legal pair of inputs. The high bits must therefore be zero. The test can reject a broken adder even when all its edges are valid. For a composed row the two 64-bit ports use pin codes 0 through 63 and 64 through 127 respectively. This wider interface uses an independently validated netlist and seven output positions. Interpret its triples once in increasing order, then collect the terminal bits into an unsigned count. The Lean model states the forward interpretation invariant for arbitrary initial scratch contents, given valid fan-in indices and fixed pin values.
