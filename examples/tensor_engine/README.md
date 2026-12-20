# A tensor engine from SATOR source to GDSII

Build a binary dot product from two small functions in [cells.sator](cells.sator). The application produces both Verilog modules, lays out one row, checks the physical connections and repairs three deliberate faults. The [animated overview](results/overview.gif) shows the workflow at 960 × 540.

## Make a layout

Run this command from the repository root with `sator` and `rustc` on your path. Choose an output name that does not exist.

```sh
sator run examples/tensor_engine/chip.sator opera/compiler.sator opera/scalar.sator -- --bytes -o row.zip examples/tensor_engine/cells.sator
```

The two `opera` files supply the SATOR compiler routines that the application calls on its input. The native backend needs the Rust toolchain to build the executable. All eight application stages run in SATOR without an external synthesis tool, layout editor or archive utility. To build the command-line tools from this checkout, run `cargo build --release --locked` and put `target/release` on your path.

[chip.sator](chip.sator) defaults to 64 pairs, seed 73 and a 2,000 ps limit. A score `s` counts equal pairs. The dot product of the corresponding signed unit values is `2s - 64`. Open `best.png` for the winning route and `best.gds` for its geometry. These Bash commands compare the full search table with the [recorded run](results/timing.csv).

```sh
demo=examples/tensor_engine
unzip -q row.zip -d row
cmp row/timing.csv "$demo/results/timing.csv"
```

| Placement | Maximum arrival | Slack | Conductor length | Tracks |
| --- | ---: | ---: | ---: | ---: |
| Construction order, ID 0 | 2,576 ps | −576 ps | 30,718.24 µm | 53 |
| Selected, ID 17 | 1,915 ps | +85 ps | 12,949.44 µm | 23 |

The CSV counts wire in 20 nm units. Both layouts have 1,021 directed edges and critical output ID 673. The 661 ps improvement is an estimate under the [delay model](../../research/layout-timing.md). This is an abstract two-metal layout with no characterized process, extracted transistor model or signoff timing. The search compares 25 candidates and makes no claim of global optimality.

## Eight stages in SATOR

1. [Read and lower the source](source.sator) using the [scanner](../../opera/compiler.sator) and [scalar reader](../../opera/scalar.sator). Emit `match4.v` and `merge.v` from the typed instructions.
2. [Parse the RTL](layout/frontend.sator) and [synthesize one-bit gates](layout/rtl.sator). The [accepted grammar](../../research/layout-logic.md) covers single-driver combinational modules with the scalar emitter's port and wire conventions.
3. [Compose the row](layout/compose.sator). Check every legal input pair for both operators, 256 for `match4` and 4,096 for `merge`. At full width, 16 match counters and 15 additions produce a seven-bit score.
4. [Place and route](layout/route.sator) the graph using construction order, traversal orders and interval centers. Assign horizontal trunks to tracks and connect vertical drops through vias.
5. [Write and reread GDSII](layout/gds.sator). Check [design rules and connectivity](layout/geometry.sator) against the intended terminals using the actual rectangles.
6. [Replay timing](layout/timing.sator) for each placement. Prefer lower maximum arrival, then less wire, then fewer tracks. Keep the earlier candidate on an exact tie. Reject an infeasible deadline.
7. [Inject faults and repair](layout/repair.sator). Remove a via, split a trunk and join two separate trunks on independent copies. Reconstruct the selected route from the reference graph and check the serialized result again.
8. [Render graphs and images](layout/dataset.sator) and [assemble a deterministic ZIP](layout/bundle.sator). The [archive writer](layout/archive.sator) stores 26 files with fixed metadata.

Each of `base`, `best`, `via`, `open` and `link` has a GDSII stream, a JSON graph, a 1,024 × 576 PNG and a `-rgb.png` layer mask. Red, green and blue mark metal one, metal two and vias. The three `-fix.gds` files must equal `best.gds` byte for byte. In a faulty sample the graph records design intent and the rectangles show the fault. Use the [graph schema](../../research/layout-dataset.md) for dimensions and exclude `valid` and `rule` from prediction inputs.

## Run the five entry points

The first command uses `main`. The other four entries take explicit dimensions. Use 4, 8, 16, 32 or 64 pairs, a `U32` seed and a delay limit in picoseconds. A zero limit disables the deadline. Continue in the same shell after extracting `row.zip`.

```sh
tensor_row() {
  local entry="$1"
  shift
  sator run "$demo/chip.sator" opera/compiler.sator opera/scalar.sator --entry "$entry" -- "$@"
}

tensor_row explore --bytes -o explicit.zip "$demo/cells.sator" 64 73 2000
tensor_row fromRTL --bytes -o from-rtl.zip row/match4.v row/merge.v 64 73 2000
cmp row.zip explicit.zip
cmp row.zip from-rtl.zip

tensor_row layoutRule "$demo/cells.sator" row/best.gds 64 73 2000
for fault in via open link
do
  tensor_row layoutRule "$demo/cells.sator" "row/$fault.gds" 64 73 2000
  tensor_row repair --bytes -o "$fault.gds" "$demo/cells.sator" "row/$fault.gds" 64 73 2000
  cmp "$fault.gds" row/best.gds
done
```

`layoutRule` prints a scalar status. Expect `0` for the selected layout, `5` for the missing via, `14` for the open and `15` for the short. It returns `99` when the source or search fails. `repair` requires a parseable stream in the [supported GDSII profile](../../research/layout-geometry.md). It normalizes geometry to the selected reference, so pass the same source, width, seed and limit.

The [byte interface](../../research/kernel-bytes.md) reads each `Array(U32)` argument from a regular file of at most 32 MiB, widening each byte to one word. `--bytes` writes one checked byte per word to stdout with no prefix or added newline. Put `-o NEW_FILE` immediately after `--bytes` for exclusive creation. Empty results, words above 255 and existing destinations fail with nonzero status. Check the exit status before using a file because an I/O failure can leave a partial write.

Try an unsupported width, a deadline one picosecond too short and a malformed GDSII stream. Each command should fail without creating the requested file.

```sh
! tensor_row explore --bytes -o bad-width.zip "$demo/cells.sator" 12 73 2000
! tensor_row explore --bytes -o late.zip "$demo/cells.sator" 64 73 1914
! tensor_row repair --bytes -o bad.gds "$demo/cells.sator" row/timing.csv 64 73 2000
test ! -e bad-width.zip && test ! -e late.zip && test ! -e bad.gds
```

## Audit the default run

[The executable audit](audit.sator) checks the two truth tables, all 65 row scores, malformed and incorrect RTL, the 1,915 ps boundary, all 25 timing records, physical readback, faults, repeated repair, five graphs and the ZIP. It expects the supplied source and defaults.

```sh
sator run examples/tensor_engine/audit.sator opera/compiler.sator opera/scalar.sator --entry audit -- --bytes examples/tensor_engine/cells.sator
sator run examples/tensor_engine/audit.sator opera/compiler.sator opera/scalar.sator --entry auditCode -- examples/tensor_engine/cells.sator
```

Success prints `PASS` with a newline and `0` respectively. On failure `audit` returns an empty array and `--bytes` fails. `auditCode` reports 1–9 for source or cells, 10–19 for the row or timing, 20–29 for geometry or graphs, 35, 44 or 45 for faults and 50 for the archive. This is a regression check. The Lean proofs below cover mathematical models.

## Companion FPGA experiment

The [streaming engine](../../research/tensor-engine.md) uses ten reprogrammable 64-bit weight rows. Reset, load all ten rows and present one vector on each eligible clock. After filling, the pipeline can deliver ten seven-bit scores per clock, or 640 bit comparisons per vector. A new bank takes ten write clocks. Reset and writes do not accept samples.

The four bits of a schedule mask enable registers after the first four levels. A final output register is mandatory. Latency in clocks is one plus the number of set bits. [Measurements](results/measurements.json) cover all 16 masks and routing seeds 1, 2 and 3. Each candidate uses its lowest internal frequency rounded down to kHz and its largest occupied cell count.

Under a cap of 3,840 cells and three clocks, [choose.sator](choose.sator) selects **mask 5**. It uses 3,091 of 7,680 logic cells and 1,468 flip-flops. The three clock estimates are 141.442, 142.572 and 139.470 MHz. Mask 0 uses 3,019 cells and one clock with a minimum of 70.028 MHz. Mask 13 reaches 146.821 MHz but needs four clocks. These are routed internal timing estimates. They exclude board I/O, bank loading and host work.

### Replay the measured choice

This one-line example uses `jq` to pack the saved values for SATOR. The high word is kHz and the low word is cells, in mask order.

```sh
sator run examples/tensor_engine/choose.sator -- 3840 3 $(jq -r 'sort_by(.mask)[] | .khz * 4294967296 + .cells' examples/tensor_engine/results/measurements.json)
```

Expect `5`. An infeasible cap returns `16`. The rule maximizes frequency, then prefers fewer cells, fewer cycles and the lower mask.

### Check the proofs, plans and RTL

Use [Lean 4.36.0](../../lean-toolchain), Bash and a new output directory. The following commands check the layout and tensor models, regenerate all schedules and run the [independent Lean replay](review.lean). Each [plan](plan.sator) uses `--raw` for 310 little-endian words. Each [wrapper](wrapper.sator) uses `--bytes` for Verilog text. Only the optional measurement replay at the end of this block requires `jq`.

```sh
set -e
demo=examples/tensor_engine
out="$PWD/tensor-check"
mkdir "$out"
export LEAN_PATH="$out"
for module in Core KernelBytes TensorEngine TensorTransition TensorDecision \
  LayoutSource LayoutLogic LayoutRow LayoutGeometry LayoutTiming LayoutRepair LayoutDataset LayoutArchive
do
  lean -DwarningAsError=true -o "$out/$module.olean" "proof/$module.lean"
done

tenet prove "$demo/wrapper.sator" --entry wrapper
tenet prove "$demo/digits.sator"
sator build "$demo/plan.sator" -o "$out/plan"
sator build "$demo/wrapper.sator" --entry wrapper -o "$out/wrapper"
for mask in {0..15}
do
  dir=$(printf '%s/cut_%02d' "$out" "$mask")
  mkdir "$dir"
  "$out/plan" --raw "$mask" > "$dir/plan.bin"
  "$out/wrapper" --bytes -o "$dir/engine.v" "$mask"
done
lean -DwarningAsError=true --run "$demo/review.lean" all "$out"

table="$demo/results/measurements.json"
chosen=$(sator run "$demo/choose.sator" -- 3840 3 $(jq -r 'sort_by(.mask)[] | .khz * 4294967296 + .cells' "$table"))
printf '3840 3 %s\n' "$chosen" > "$out/choice.txt"
jq -r 'sort_by(.mask)[] | [.mask, .khz, .cells] | @tsv' "$table" >> "$out/choice.txt"
lean -DwarningAsError=true --run "$demo/review.lean" choice "$out/choice.txt"
```

The replay compares all 4,960 instructions and all 16 exact wrapper files. It checks the winner against the supplied measurement table. [TensorEngine.lean](../../proof/TensorEngine.lean) covers score arithmetic, widths, scheduling, programming, validity and selection. The replay trusts the measurement inputs. TENET separately checks five bounds and shape obligations for the wrapper and 68 for the digit classifier.

### Measure a routed design

Continue with OPERA, TENET, Yosys, nextpnr-ice40, IceStorm and `jq` for the reports. The FPGA experiment uses optimized scalar RTL checked against [contracts.sator](contracts.sator). The layout ZIP contains the unoptimized modules emitted inside SATOR. Keep the two sets of artifacts in separate directories.

```sh
for op in match4 merge
do
  opera verilog "$demo/cells.sator" --verified --entry "$op" --contract "$demo/contracts.sator" -o "$out/$op.v"
  tenet fpga "$demo/cells.sator" --entry "$op" --contract "$demo/contracts.sator" -o "$out/$op.gates.v"
done

pcf="$PWD/$demo/hx8k.pcf"
for dir in "$out"/cut_*
do
  (
    cd "$dir"
    yosys -p 'read_verilog ../match4.v ../merge.v engine.v; synth_ice40 -top tensor_engine -json chip.json; write_verilog -noattr gates.v'
    for seed in 1 2 3
    do
      nextpnr-ice40 --hx8k --package ct256 --pcf "$pcf" --json chip.json \
        --asc "seed-$seed.asc" --report "seed-$seed.json" --freq 100 --timing-allow-fail --seed "$seed"
      icepack "seed-$seed.asc" "seed-$seed.bin"
      jq '[([.fmax[].achieved] | min * 1000 | floor), .utilization.ICESTORM_LC.used]' "seed-$seed.json"
    done
  )
done
```

For just the selected mask, use `for dir in "$out"/cut_05`. The 100 MHz target allows timing misses so that every schedule receives a report. The [pin assignment](hx8k.pcf) is for this comparison. A replay with Yosys 0.72+19 and nextpnr-ice40 0.11.1-185-g9760c32f reproduced the recorded mask 5, seed 1 bitstream hash. Tool and device database changes can affect the results. No board is programmed.

[Verification results](results/verification.json) also record a separate [transition comparison](../../research/tensor-transition.md) for all masks. Yosys and ABC compared combinational functions of aligned register state and inputs. For mask 5 the comparison covered 1,468 next-state bits and 72 outputs and rejected a rewired register. The routing commands above do not repeat this extraction. [TensorTransition.lean](../../proof/TensorTransition.lean) derives agreement over time given matched initial states and one-step equivalence. The extraction, state correspondence, cell models, solver results and bitstream tools remain trusted.

## Reproduce the digit predictions

[digits.sator](digits.sator) computes six banks of ten scores per image. It takes each digit's maximum across banks and picks the lowest digit on a tie. [TensorDecision.lean](../../proof/TensorDecision.lean) proves the score and tie rule for arbitrary images and weights. Training and accuracy remain empirical.

The first held-out image gives `0`. The following Bash loop uses unsigned decimal arguments for the 64-bit words in [inputs.txt](digits/inputs.txt).

```sh
demo=examples/tensor_engine
sator run "$demo/digits.sator" -- 1744058969298844696
sator build "$demo/digits.sator" -o digits
hits=0
total=0
while read -r hex label
do
  image=$(printf '%u' "0x$hex")
  prediction=$(./digits "$image")
  if [ "$prediction" = "$label" ]
  then
    hits=$((hits + 1))
  fi
  total=$((total + 1))
done < "$demo/digits/inputs.txt"
printf '%d/%d\n' "$hits" "$total"
```

Expect **1,602/1,797** correct (89.15%). The [recorded evaluation](results/verification.json) counted 107,820 row scores and 219 ties. The [model and provenance](digits/model.json) include the six fitted banks, split details and source hashes. The 3,823 training images are separate from the held-out set. Each 8 × 8 input uses a threshold of 8 with the top left in bit zero.

Data adapted from E. Alpaydin and C. Kaynak, *Optical Recognition of Handwritten Digits* (1998), [UCI Machine Learning Repository](https://doi.org/10.24432/C50P49), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The inputs are thresholded in original order with their labels preserved.

## What the checks establish

The [layout models](../../research/README.md) establish properties of typed operations, graph composition, coordinates, timing, repair and byte formats under explicit assumptions. The executable audit exercises one fixed example. Compiler translation, the native runtime, file I/O and correspondence between the running code and the models remain trust boundaries. The FPGA checks use independent tools and a different physical model. Neither experiment certifies a fabricated chip.
