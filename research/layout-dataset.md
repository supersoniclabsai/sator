# Layout graphs and raster samples

## Purpose

For each placement seed, keep the intended logical graph, the measured timing labels and the actual geometry together. A disconnected wire can leave the logical edges unchanged. The [physical checker](layout-geometry.md) derives validity from the shapes. A model that predicts faults should use the geometry or its rasterization. Exclude the answer fields `valid` and `rule` from training features. Group all seeds and induced faults for one source circuit when splitting a dataset. Variants of one circuit share almost all of their structure, so random image splits can overstate generalization.

## Graph contract

`layoutGraph` emits [JSON](https://www.rfc-editor.org/rfc/rfc8259) in ASCII with a final LF. Every number is an integer representable exactly in binary64. The scalar fields are `schema` (version 1), `circuit` (caller ID), `seed`, `valid` (one for a pass and zero for a fault), and `rule` (zero for success, 1 through 6 for a geometry failure, 10 or above for an LVS failure). `extent_nm` gives maximum right and top coordinates relative to (0, 0).

| Array | Record | Interpretation |
| --- | --- | --- |
| `nodes` | `[kind,pin,slot,x_nm,y_nm,arrival_ps,pred]` | The zero-based row index is the node ID. Kind uses the [logical netlist](layout-logic.md). Pin is the input or output bit ID, or `null` for internal nodes. Nominal cell centers are (800 + 1200 × slot, 400) nm. Arrival is in picoseconds. The chosen predecessor on a maximum path uses 4294967295 for no predecessor. |
| `edges` | `[driver,sink,pin]` | Each directed edge starts at the driver Y pin. Destination 0 means A, 1 means B. Two connected inputs produce two edges even when their driver matches. |
| `rects` | `[layer,datatype,left,bottom,right,top]` | Complete six-word [GDS geometry](layout-geometry.md) in input order, in nm. All geometry from an injected fault is retained. |

The input is a generated layout. Check array lengths, graph structure and the bounds of the GDS rectangle profile before allocation. Geometry that fails the design rules can be structurally well-formed and must remain exportable. The nominal node location and the actual shapes can then differ. A format error returns an empty array. The profile allows up to 4,096 nodes and 32,768 rectangles. Use a 1,024-byte header and punctuation allowance, 78 bytes per node including both edges, and 54 bytes per rectangle. The longest internal row has seven numbers or `null` and at most two 14-byte edges. An output with a ten-digit pin has only one edge. The allocation therefore fits in 2 MiB and scales with the actual graph.

## Images

`layoutImage` returns an RGB [PNG](https://www.w3.org/TR/png-3/) at 1024 × 576 pixels. Normalize physical x and y independently to 992 × 544 pixels inside a 16-pixel margin. Positive physical y points toward the top of the image. The aspect ratio is intentionally normalized, so recover dimensions and connectivity from the graph. Each positive-area rectangle maps to all pixels touched over a positive area. Scale lower ends with floor and upper ends with ceiling using 64-bit intermediate products.

Mode 0 encodes metal 1 in red, metal 2 in green and vias in blue. Each channel is independently zero or 255. Overlaps are additive and an empty pixel is black. Cell outlines stay in the graph. Projected via and metal shapes can occupy the same pixel even when physically distinct. Mode 1 is a presentation view using navy `#152741`, blue `#3a51a9`, cream `#f3f1e8` and amber `#e18a46`. It accents contacts and distinguishes layers. Use the mask for categorical processing. Unknown layers and invalid modes produce no image.

Use rectangular coverage differences so a large pile of overlapping shapes cannot require rectangle count times pixel count operations. An inclusive prefix sum in both directions recovers the occupancy of each pixel. Store one filter byte (zero) before each RGB scanline. Wrap 16 complete rows per stored [DEFLATE](https://www.rfc-editor.org/rfc/rfc1951) block and 36 blocks per [zlib](https://www.rfc-editor.org/rfc/rfc1950) stream. The final Adler-32 covers the uncompressed scanlines. Each PNG chunk has a big-endian length and a reflected CRC-32 over its type and data. The public `dsCrc` uses the same byte checksum for archive members. This checksum detects transmission errors. The PNG has exactly 1,770,291 bytes, including signature, IHDR, IDAT and IEND.

## Verification scope

[LayoutDataset.lean](../proof/LayoutDataset.lean) models graph and image bounds, scaling, coverage, stored blocks and the byte-table recurrence. The model assumes correspondence between the emitted field values and the trusted layout inputs. Test the resulting streams with independent JSON, PNG and checksum readers. Check both masks and previews, valid and faulty shapes, sentinel handling, graph direction, via priority, maximal coordinates and rejection before unsafe indexing. Timing estimates and physical validity come from upstream stages.
