# Placing and timing a binary dot product

The input is the [composed logic graph](layout-row.md) in topological order. The physical model uses [one row of cells](layout-geometry.md), two metal layers and a via cut. This is a reproducible problem in channel routing. It has no calibrated process corner. All lengths use integer nanometers and all model delays use integer picoseconds. Keep these results separate from the routed [FPGA experiment](tensor-engine.md).

## Placement and channel assignment

Keep the logical node order fixed. A placement is a permutation from node ID to slot. Compare four strategies. The first uses construction order. The second walks backward from the output pins and places each shared input cone once in postorder. Vary the output traversal and the two child orders to explore layouts without changing the gates or their terminal names. A refinement ranks neighboring gates by their average incident position. The fourth strategy uses the natural pairing of the input bit positions. Propagate the lowest and highest contributing bit at every gate. Give each node the midpoint of those positions as a sorting key. Each local reduction then stays near its leaves, and each result stays between its two contributing subtrees. Vary the order of tied nodes and try both raw and refined orders. Keep deterministic tie breaks and move whole cells, including their pins.

For each used output driver, take the smallest and largest x coordinates of its output and all the inputs it drives. The interval is a single horizontal trunk. Process intervals by increasing left end. Reuse the first track whose previous rightmost contact is at least 220 nm to the left. Otherwise open a new track. This is a [left-edge channel assignment](https://doi.org/10.1145/800158.805069) specialized to unique vertical pin columns. At the moment a new track opens, all the prior tracks have a trunk conflicting with the incoming interval. This yields a lower bound on the track count for those intervals. Every route has one metal-one stem per pin, one via at its top and a metal-two trunk spanning all drops. The center of track k is 1000 + 260k. Geometry and connectivity are independently recovered from the serialized GDSII.

## Maximum arrival

In [static timing analysis](https://github.com/The-OpenROAD-Project/OpenSTA), an arrival at a combinational output depends on the maximum of the incoming arrivals, each advanced by the appropriate delay. The example has one combinational group, a launch time of zero and one common maximum delay constraint at the output pins. Use the following explicit research model.

| Quantity | Model in ps |
| --- | ---: |
| Constant, input or output pad | 0 |
| Inverter | 12 |
| AND or OR | 19 |
| XOR | 31 |
| Two vias per path | 6 |
| Interconnect | One per 500 nm, rounded up |
| Driver load | Two per driven pin |

For an arc from Y to A or B, take the horizontal distance plus twice the distance from the pin line at 500 nm to the trunk. Include both via and load terms. At a two-input cell choose the later arrival including the incoming route. Choose A on an exact tie. Record the predecessor and compute the maximum over terminal outputs. The path can be followed backwards to a primary input or constant. Record total conductor length separately. It counts a shared trunk and each drop once. The model estimates maximum delay and signed slack under its stated assumptions. There is no clock tree, hold analysis, characterized library, extracted RC or signoff timing in this experiment.

## Repair and verification

For a timing failure try alternative physical placements, reroute and time each. Among checked placements prefer the smallest maximum arrival, then the smallest total wire length and then fewer tracks. Keep the earlier candidate on an exact tie. Failure to meet a hard budget must be observable. A repair of an imported stream has a known reference netlist and placement. Reject malformed binary input. On a geometry or partition error, reconstruct routing and cell geometry from the trusted placement. Read back the new stream and verify it again. A clean input can be retained only after its identity and physical checks pass. Synthetic defects serve as negative controls and as labels for the [AI dataset](layout-dataset.md).

[LayoutTiming.lean](../proof/LayoutTiming.lean) relates permutations, channel assignment, the geometric route length, the recurrence for maximum arrival and the selection policy. The proof concerns this model. The SATOR implementation, the coordinate extraction and the delay assumptions are independently testable boundaries. Search covers a finite set of placements. It establishes no optimum over arbitrary floorplans.
