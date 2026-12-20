# Repair, placement and labeled defects

## Constraints

An optimizer needs a trustworthy target. Regenerate the [logic graph](layout-row.md) from two source operators and validate its terminals. Use one fixed graph, one routing model and one delay law in a run. No repair changes a gate function, a source, an operand, a clock budget or a design rule. All cells, including input and output pins, may move. A circuit ID is the number of bipolar input pairs in a row.

The [search](layout-timing.md) evaluates construction order (candidate 0), eight traversal orders with and without local refinement (1–16), and four interval-center orders with and without refinement (17–24). The seed controls child order and selected tie breaks. Different indices can produce the same placement. Verify every candidate through a binary round trip, physical extraction and independent timing replay before comparison. Reject the entire search on an internal failure. Accept the winning candidate only if it meets the requested delay. A bound of zero disables the timing constraint.

## Faults

Create deliberate defects on separate copies of the selected layout. Keep every coordinate GDSII-representable. The reference netlist, timing labels and placement remain those of the intact parent. The graph of a defect represents intent and the rectangles record the observed layout. An invalid layout has no asserted electrical timing.

| Name | Physical change | Required observation |
| --- | --- | --- |
| via | Remove a via and leave its two conductors in place | DRC rejects an uncovered contact |
| open | Split a trunk so its first contact is isolated and the remainder starts at the next contact | DRC passes and LVS finds an open |
| short | Join two adjacent disjoint trunks on one track across their gap | DRC passes and LVS finds a short |

Splitting preserves the width, via enclosure and clearance at each original contact. Joining fills only the gap between adjacent horizontal intervals. The tests require a physical violation and both kinds of connectivity failure. The ordinary result contains the unchanged and failed samples as distinct entries. The fault classification must follow from [geometric readback](layout-geometry.md) of the actual bytes.

## Repair policy

A caller provides the source, row width, placement seed and constraint together with a potentially damaged GDSII stream. Reject an unparsable stream. Recompute the target placement and evaluate the incoming geometry against it. If the terminal partition is broken or a placement is different, reroute the original netlist at the selected positions. A physically legal alternative may still differ from the timed target. Normalize it to the target and recheck the result. Preserve a canonical, clean stream exactly. Replaying the repair on its own result must preserve all bytes.

The approach rebuilds the complete channel. There is no promise of minimal edits. The same mechanism can repair an earlier candidate that misses the delay budget. An impossible budget has no successful repair. [LayoutRepair.lean](../proof/LayoutRepair.lean) covers the release predicate, idempotence and the two distinct ways to break a net partition. Geometry parsing, faithful checks, tool execution and the physical model are assumptions. Keep train and validation splits separate by source design and group related placements with their faults. These examples are a controlled dataset generator and a small test corpus.
