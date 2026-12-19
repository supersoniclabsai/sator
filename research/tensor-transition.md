# Whole-circuit equivalence for the tensor engine

A [schedule and its wrapper](tensor-engine.md) describe how a sample traverses the pipeline. Synthesis can change the implementation of every register enable, reset and adder. Check the complete synchronous transition against the mapped iCE40 circuit, including the programming path and the state between operators. A comparison of output samples alone can miss a wrong update until a later cycle.

## State correspondence

Elaborate the wrapper with its two scalar modules. Separately elaborate the synthesized Verilog with the iCE40 simulation cells from the same Yosys installation. Use [flatten](https://yosyshq.readthedocs.io/projects/yosys/en/latest/cmd/flatten.html), memory expansion and [dffunmap](https://yosyshq.readthedocs.io/projects/yosys/en/latest/cmd/dffunmap.html) to make synchronous enables and resets part of the next-state logic. Inspect the resulting [JSON](https://yosyshq.readthedocs.io/projects/yosys/en/latest/cmd/write_json.html) before cutting any registers.

Require a single rising edge on `clk`. It must drive only register clock inputs. Replace each positive-edge D flip-flop by an unconstrained present-state input at Q and an observed next-state output at D. Count every bit of a multi-bit cell. Give both circuits one common order.

| Register group | Width and order |
| --- | --- |
| Valid tokens | Input register followed by one bit per registered level |
| Loaded flags and sample | 10 then 64 bits |
| Weights | Ten rows of 64 bits. The low four bits of `uR_T.v1` correspond to bits `4T` through `4T+3` of `weights[R]`. |
| Registered reductions | Rows 0 through 9, slots in ascending order and low bits first. Include the final seven bits per row at slot 30 exactly once. |

At level `k` each row has `16 / 2^k` nodes of width `3 + k`. The last level is always registered. Expect 786 state bits for mask 0, 1,468 for mask 5 and 1,910 for mask 15. Require the named locations on each side to form a bijection with all extracted Q bits. Match D through its own Q in the same cell. Reject missing or repeated locations, unexpected registers, unknown values on data connections, free internal inputs, clock-dependent data and remaining sequential logic.

## Boolean comparison

At an edge the external data comprises 71 independent bits for reset, write, input valid, row and data. Drive both circuits with these same bits and the same arbitrary state in the common order. Compare every next-state bit and all 72 current output bits for ready, output valid and scores. Include invalid cycles and states that reset would make unreachable. Never assume that either operand bank contains a particular model.

Lower the two combinational functions to [AIGER](https://fmv.jku.at/aiger/) and verify port counts and alignment before using [ABC combinational equivalence checking](https://people.eecs.berkeley.edu/~alanmi/abc/abc.htm). A single differing output or next-state bit witnesses failure. Accept only a completed equivalence decision. A timeout or inconclusive solver result cannot certify a schedule. As a negative control, rewire one sample register on a copy of the mapped circuit while preserving its state labels. Its next value must disagree for some pair of input bits even if the current scores match.

## Scope of the proof

The [Lean theorem](../proof/TensorTransition.lean) gives an exact connection between the absence of a one-step counterexample and agreement on every cycle. Two independent state encodings may differ by a permutation. Assuming the same initial bits under that correspondence and one common sequence of external inputs, induction preserves the correspondence and all observed outputs. Conversely, a one-step mismatch already contradicts this property at the first edge.

The proof is conditional on the state correspondence and the Boolean comparison. The extractor, synthesis models, AIG conversion and solver are trusted. The result concerns two-valued logic sampled at rising edges. It does not establish equal uninitialized hardware contents, analog timing, physical routing, bitstream correctness or four-valued simulation behavior.
