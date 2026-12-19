import TensorEngine

/-! Read the schedule, netlist wrapper and selection as data. The
independent emitter works from the mathematical layout in TensorEngine.
The scalar modules themselves come from TENET's checked output path. -/
open Sator.TensorEngine System

private def header := r#"module tensor_engine(
  input wire clk, reset, write, in_valid,
  input wire [3:0] row,
  input wire [63:0] data,
  output wire ready, out_valid,
  output wire [69:0] scores
);
  localparam D = @DELAY@;
  reg [63:0] weights [0:9];
  reg [63:0] sample_data;
  reg [9:0] loaded;
  reg [D:0] token;
  assign ready = &loaded;
  assign out_valid = token[D];
  always @(posedge clk) begin
    sample_data <= data;
    if (reset) begin
      token <= 0;
      loaded <= 0;
    end else begin
      token <= {token[D-1:0], in_valid && !write && ready};
      if (write && row < 10) begin
        weights[row] <= data;
        loaded[row] <= 1;
      end
    end
  end
"#

private def term (value : String) (padding : Nat) :=
  "{" ++ toString padding ++ "'d0," ++ value ++ "}"

private def render (c : Cell) : String := Id.run do
  let id := s!"{c.row}_{c.slot}"
  let (op, left, right) := if c.level = 0 then
    ("match4", term s!"sample_data[{c.a + 3}:{c.a}]" 28,
     term s!"weights[{c.row}][{c.b + 3}:{c.b}]" 28)
  else
    ("merge", term s!"n{c.row}_{c.a}" (33 - c.bits),
     term s!"n{c.row}_{c.b}" (33 - c.bits))
  let mut s := s!"  wire [31:0] w{id};\n  st_{op} u{id}({left}, {right}, w{id});\n"
  let view := s!"[{c.bits - 1}:0]"
  if c.cut = 0 then
    s := s ++ s!"  wire {view} n{id} = w{id}{view};\n"
  else
    s := s ++ s!"  reg {view} n{id};\n  always @(posedge clk) n{id} <= w{id}{view};\n"
  if c.level = 4 then
    s := s ++ s!"  assign scores[{c.row * 7 + 6}:{c.row * 7}] = n{id};\n"
  return s

private def wrapper (mask : Nat) :=
  header.replace "@DELAY@" (toString (latency mask)) ++
    String.join ((layout mask).map render) ++ "endmodule\n"

private def word (b : ByteArray) (i : Nat) :=
  b[4*i]!.toNat + 256 * b[4*i+1]!.toNat +
  65536 * b[4*i+2]!.toNat + 16777216 * b[4*i+3]!.toNat

private def review (dir : FilePath) (mask : Nat) : IO Unit := do
  let b ← IO.FS.readBinFile (dir / "plan.bin")
  unless b.size = 1240 && matchesPlan mask ((List.range 310).map (word b)) do
    throw (IO.userError s!"schedule mismatch for mask {mask}")
  let rtl ← IO.FS.readBinFile (dir / "engine.v")
  unless rtl == (wrapper mask).toUTF8 do
    throw (IO.userError s!"RTL mismatch for mask {mask}")

private def runs : List Nat → Option (List Run)
  | [] => some []
  | m :: k :: c :: tail => return { mask := m, khz := k, cells := c } :: (← runs tail)
  | _ => none

private def checkChoice (file : FilePath) : IO Unit := do
  let items := (← IO.FS.readFile file).splitToList (·.isWhitespace) |>.filter (!·.isEmpty)
  unless items.length = 51 && items.all (·.length ≤ 10) do
    throw (IO.userError "expected limits, the chosen mask and sixteen measurement triples")
  let some (area :: cycles :: mask :: values) := items.mapM String.toNat?
    | throw (IO.userError "invalid measurement")
  let some xs := runs values | throw (IO.userError "incomplete measurement")
  let some winner := xs.find? (·.mask == mask) | throw (IO.userError "unknown mask")
  unless verifies area cycles xs winner do throw (IO.userError "selection mismatch")
  IO.println s!"Verified mask {mask} at {winner.khz} kHz under {area} cells and {cycles} cycles"

def main (args : List String) : IO Unit := do
  match args with
  | ["all", dir] =>
    for mask in [:16] do
      let code := if mask < 10 then "0" ++ toString mask else toString mask
      review (FilePath.mk dir / ("cut_" ++ code)) mask
    IO.println "Verified 16 schedules, 4960 cells and 16 exact RTL wrappers"
  | ["one", dir, arg] =>
    let some mask := arg.toNat? | throw (IO.userError "expected a mask")
    review dir mask
    IO.println s!"Verified mask {mask}"
  | ["choice", file] => checkChoice file
  | _ => throw (IO.userError "expected all DIR, one DIR MASK or choice FILE")
