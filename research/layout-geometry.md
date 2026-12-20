# Physical checks and binary layout exchange

## Scope

This [tensor engine](tensor-engine.md) uses an educational, abstract standard-cell layout. The shapes describe cell outlines, named pin positions and routed conductors. Geometric and connectivity checks operate on rectangles. They do not qualify a cell library, extract transistors or implement a foundry process design kit.

## Geometric contract

A rectangle has six words in the order layer, datatype, left, bottom, right, top. All dimensions are in nanometers. Require strictly positive width and height. Bound a layout by 32,768 rectangles and a netlist by 4,096 nodes. A cell in slot `s` has lower left corner `(200 + 1200s, 200)`, width 1,200 and height 400. Its datatype on layer 10 identifies the [logical primitive](layout-logic.md). The outlines may abut. Pin centers have y coordinate 500. The A, B and Y x offsets are 200, 600 and 1,000 relative to the cell. Thus contact site `p = 3s + j` has x coordinate `400(p + 1)`. There are at most 12,288 sites.

The router uses a single horizontal trunk for each routed net. A vertical drop at each participating pin joins the trunk through one via. All three routing layers use datatype zero.

| Layer | Shape | Checks |
| --- | --- | --- |
| 1 | Vertical metal | Width 120, bottom 440, centered at a pin site and ending 60 beyond its via center |
| 2 | Horizontal metal | Height 120, center at y ≥ 1,000, spanning from 60 before its first via to 60 after its last |
| 3 | Via | Square of side 60, centered at the crossing of its two metals |

Use a minimum same-layer spacing of 100 along at least one axis. Distinct sites give gaps of at least 280 on layer 1 and 340 on layer 3. Check every pair of horizontal trunks whose x projections overlap. Different endpoint sites already give a horizontal gap of at least 280 for disjoint projections. The vertical center separation must then be at least 220 for overlapping projections. Require at least 20 of metal enclosure on all sides of a via. The canonical centers give 30, so even a slightly displaced center that still fits the minimum enclosure is outside this router profile. A crossing without a via leaves the two metals electrically separate.

## Extraction and comparison

Index vertical rectangles and vias independently by site, reject duplicates and require their centers to agree at the top of each drop. For every trunk scan its covered sites for actual vias at its height. Assign the index of that physical trunk to each such contact, require both terminal vias and reject any contact assigned twice or with no trunk. This reconstructs a component per horizontal metal. The key invariant is that each participating vertical and its unique via belong to exactly one trunk. A path can only follow these contacts. No through path can join two trunks because of the spacing and one-via rules.

Validate the placement permutation and the identity of every cell by slot. Recover terminal use from the primitive truth-table interface. A primary input or constant has only Y. An inverter has A and Y. Two-input gates have A, B and Y. An output pad has A only. An unused driver must have no drop. Used drivers and their sinks must all have one, with no extras on unavailable sites. Check driver references before using them. Primary input identifiers and output identifiers are independently unique 32-bit labels.

Compare the two partitions without using net names on any conductor. Each driver must name one component for all its terminals and each extracted component must have one driver. The first map prevents opens, the reverse map prevents shorts. Check both directions even when the numbers of components agree. The bounded scans use one table per slot, contact or trunk. The worst case visits fewer than 51 million trunk-to-site pairs plus fewer than 8.4 million trunk pairs. A layout with more than 4,096 trunks is outside this model.

## Stream format

Write a flat GDSII library containing a single structure. See the [GDSII record descriptions](https://www.artwork.com/gdsii/gdsii/page3.htm) and the [KLayout layout interface](https://www.klayout.de/doc-qt5/code/class_Layout.html). The writer uses big-endian record lengths including the four-byte record header. The two tag bytes specify the record and payload type. Coordinates are nonnegative signed 32-bit database units. Record lengths and coordinates must be checked before arithmetic on word offsets.

The `UNITS` pair uses the GDSII base-16 real format. Each positive value has an exponent biased by 64 and a normalized 56-bit fractional mantissa. For a 1 nm database unit and a 1 µm user unit, use exponents −2 and −7. The mantissas are the nearest integers to `2^64 / 1000` and `2^84 / 1000000000`. Fixed library and structure dates keep the bytes reproducible.

Each rectangle takes 64 bytes. A four-byte `BOUNDARY` is followed by six-byte `LAYER` and `DATATYPE` records, a 44-byte `XY` record and a four-byte `ENDEL`. The five ordered corners are lower left, lower right, upper right, upper left and lower left again. The restricted reader rejects noncanonical records, non-byte values, open contours, reversed bounds, truncation and trailing bytes. Compare all recovered fields with the expected geometry before publishing the byte array.

The fixed prefix for library `SATOR` and structure `TOP` is 100 bytes. Two four-byte terminators follow the boundaries. Require one through 32,768 rectangles, each with layer and datatype in 0 through 255. The total size is at most 2,097,260 bytes. Stream validation is independent of routing rules. A geometrically faulty design can be exchanged and diagnosed. Use the empty array to signal invalid input to the codec, and nonzero status codes to report physical failures.

## Verification

[LayoutGeometry.lean](../proof/LayoutGeometry.lean) proves clearance of the site grid, via enclosure, component extraction for the restricted contact graph, both implications of the two-map test, and properties of the canonical binary records. The proof assumes the checker faithfully recovers the graph and field values. SATOR compilation, file I/O and an external reader remain separate trust boundaries. Check the decoded rectangles, units and counts with an independent GDSII reader. Include broken loads, shifted or missing vias, swapped cells, a legal geometry with disconnected terminals, a merged net, malformed byte records and size limits.
