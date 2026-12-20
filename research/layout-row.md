# Linking a physical row from scalar tensor cells

## Interface and scope

Use the two actual Verilog byte strings generated for [the scalar cells](../examples/tensor_engine/cells.sator). Run the [one-bit synthesizer](layout-logic.md) on each. Reject an invalid graph, a pin outside its four-bit or six-bit operand, inconsistent output pads, or a wrong value on any legal input pair. Check all 256 pairs for the match cell and all 4,096 pairs for addition, including every high zero in the 32-bit response. Both source cells must pass even when a one-leaf row needs no adder.

Link `groups` in {1, 2, 4, 8, 16}. Leaf `j` reads operand bits `4j` through `4j+3` in little-endian order. Input IDs 0 through 63 belong to the sample. IDs 64 through 127 belong to the weights. For shorter rows retain the same stride and omit unused pins. The intended result is an unsigned equal-bit count with no hidden sign or offset. The [tensor engine](tensor-engine.md) interprets this count as a bipolar dot product by subtracting the operand width from twice the count.

## Graph construction

Give the whole row one table of interned primitive gates. A short-lived array translates each scalar driver into a driver in the common table, in topological order. Constants use the two distinguished table entries. Leaves translate each input by the tile number and row stride. An adder uses the translated low bits of its two children directly and supplies zero above each child's useful width. Reuse the primitive simplifications and structural sharing of the scalar synthesizer, including propagation of these zeros. Retain only the driver IDs of the low useful outputs. Scalar output pads never become internal gates.

For an input with `2^k` leaves, level zero contributes four comparisons per score. Each pair at level `i+1` combines adjacent subtrees of `4 * 2^i` comparisons. A score at level `i` requires `3 + i` bits. Even two all-match children fit their parent. The final adder sees at most two six-bit operands. The largest row has 16 match cells and 15 additions and exposes seven outputs. Store at most 16 consecutive groups of seven driver IDs. Process a level from low to high indices, writing the new score at position `j` only after translating all child references at `2j` and `2j+1`. No future pair reads that destination. Ignore stale high bits on every read.

A reverse walk from the final output bits drops unused drivers. Renumber live nodes densely and append only the row output pads in low-to-high order. Keep the scalar synthesis limits of 32,768 interned nodes, a 65,536-slot table with at most 256 probes per insertion and a 4,096-node final graph. Return an empty graph on failure.

## Evidence

[LayoutRow.lean](../proof/LayoutRow.lean) connects primitive substitution and zero extension to the [one-bit gate model](../proof/LayoutLogic.lean). It uses the [tensor model](../proof/TensorEngine.lean) to prove the exact count, its bit width and the bipolar interpretation for arbitrary input bits. The results assume correct cell truth tables and faithful gate expansion. Parsing, compilation, physical timing, design rules and the implementation of interning remain separate checks.

Validate the compact row before evaluating it. Check every fan-in and output index, reachability, the complete set of used primary inputs and the absence of repeated pins. Exercise every attainable score, each single-bit change on each operand, all-zero and all-one words and deterministic mixed operands. Replay against an independent direct comparison of the selected bits. These probes are regression checks. Only the isolated scalar cell test exhausts every operand pair.
