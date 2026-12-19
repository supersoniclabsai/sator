"""Exercise the standalone binary64 circuit, including the mapped iCE40 cells."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

from check_soft64 import bits
from verify import ROOT, verifier

# Synthetic RTL test inputs. A transaction supplies one indexed argument per
# load and waits for a single done pulse. Reuse the circuit without reset.
BENCH = """
module test;
  reg clk=0,reset=1,start=0;
  reg [63:0] args [0:63];
  wire [5:0] idx;
  wire [63:0] result;
  wire done,trap;
  integer cycles,n=0;
  st_main dut(clk,reset,start,args[idx],idx,done,trap,result);
  always #1 clk=~clk;
  task check;
    input bad;
    input [63:0] expected;
    begin
      start=1; @(negedge clk); start=0; cycles=0;
      while (done!==1'b1 && cycles<2000000) begin @(negedge clk); cycles=cycles+1; end
      if (done!==1'b1 || trap!==bad || (!bad && result!==expected))
        $fatal(1,"case %0d: done %b trap %b result %h expected %h",n,done,trap,result,expected);
      @(negedge clk);
      if (done!==0 || trap!==0) $fatal(1,"missing end of pulse");
      n=n+1;
    end
  endtask
  initial begin
    repeat(3) @(negedge clk); reset=0;
"""
END = """
    $display("passed %0d", n);
    $finish;
  end
endmodule
"""


def simulate(root, image, rows, mapped=False):
    tb = BENCH
    for args, value in rows:
        for i, v in enumerate(args):
            tb += f"    args[{i}]=64'h{v:016x};\n"
        tb += f"    check({int(value is None)},64'h{value or 0:016x});\n"
    (root / "test.v").write_text(tb + END)
    files = [image]
    if mapped:
        cells = Path(subprocess.check_output(["yosys-config", "--datdir"], text=True).strip())
        subprocess.run(["yosys", "-q", "-p", f"read_verilog {image.name}; synth_ice40 -top st_main; "
                        "check -assert; write_verilog -noattr gates.v"], cwd=root, timeout=180, check=True)
        files = [cells / "ice40/cells_sim.v", "gates.v"]
    subprocess.run(["iverilog", "-g2012", "-DNO_ICE40_DEFAULT_ASSIGNMENTS", "-s", "test", "-o", "sim",
                    *files, "test.v"], cwd=root, timeout=60, check=True)
    p = subprocess.run(["vvp", "sim"], cwd=root, timeout=300, capture_output=True, text=True)
    if p.returncode or f"passed {len(rows)}" not in p.stdout.splitlines():
        raise SystemExit(f"{image.name}: {p.stdout} {p.stderr}")
    print("synthetic inputs", image.name, "iCE40 cells" if mapped else "RTL", p.stdout.splitlines()[0], flush=True)


def main(tenet, tmp):
    def run(*cmd, env=None):
        subprocess.run(cmd, cwd=tmp, env=env, timeout=480, check=True)

    def fixture(name, text):
        src = tmp / (name + ".sator")
        src.write_text(text, encoding="ascii")
        return src

    def build(src):
        image = tmp / (src.stem + ".v")
        run("node", ROOT / "tools/opera.mjs", "seed.wasm", src, "--binary64", "--verilog", "-o", image)
        return image

    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    parts = [ROOT / "opera/text.sator", ROOT / "opera/rtl64.sator"]
    (tmp / "writer.sator").write_bytes(b"\n".join(p.read_bytes() for p in parts))
    run("node", ROOT / "tools/opera.mjs", "seed.wasm", "writer.sator", "-o", "writer.wasm")
    run(tenet, "verify", *parts, "--kernel", "--entry", "compile", "--wasm", "writer.wasm")

    source = ROOT / "examples/checked64/tree.sator"
    spec = source.with_name("spec.sator")
    args = ["257", "1.0000000000000002"]
    tree = build(source)
    run("node", ROOT / "tools/opera.mjs", "seed.wasm", source, "--binary64", "-o", "tree.wasm")
    run(tenet, "verify", source, "--binary64", "--verilog", tree, "--wasm", "tree.wasm",
        "--contract", spec, "--result", "33153", "--", *args)
    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    if not lean:
        raise SystemExit("expected Lean")
    empty = tmp / "empty"
    empty.mkdir()
    run(sys.executable, ROOT / "tools/compile_sator.py", source, "--binary64", "--verilog",
        "--contract", spec, "--result", "33153", "--arg", args[0], "--arg", args[1], "-o", "checked.v",
        env=dict(os.environ, SATOR_LEAN=lean, PATH=str(empty), SATOR_RUSTC=str(empty / "rustc")))
    if tree.read_bytes() != (tmp / "checked.v").read_bytes():
        raise SystemExit("SATOR produced different RTL under Lean and Node")
    step = bits(float(args[1]))
    rows = [([n, step], bits(n*(n+1)/2)) for n in [0,1,7,257]]
    simulate(tmp, tree, rows)
    simulate(tmp, tree, rows[:3], mapped=True)

    binary = "kernel def main(x: F64, y: F64): F64\n  return {}\nend\n"
    add = fixture("add", binary.format("x + y"))
    mul = fixture("mul", binary.format("x * y"))
    a, m = build(add), build(mul)
    copysign = fixture("signed", binary.format("max(x, y)"))
    simulate(tmp, build(copysign), [([bits(-0.),0], bits(-0.)), ([0,bits(-0.)],0),
                                    ([0x7ff0000000000001, bits(1.)], bits(1.))])
    mixed = fixture("mixed", """kernel def main(x: F64, n: U32, ok: Bool): F64
  y = as_double(bits_lo(x), bits_hi(x))
  z = (n * 17 + 5) % 11
  if ok
    return sqrt(abs(y)) / double(z + 1)
  else
    return double(word(y) / n)
  end
end
""")
    mixed_v = build(mixed)
    simulate(tmp, mixed_v, [([bits(-9.), 0, 1],bits(.5)), ([bits(18.75), 3, 0],bits(6.)),
                            ([bits(1.), 0, 0],None), ([bits(1.), 1, 2],None),
                            ([bits(1.), 1 << 32, 1],None), ([bits(-9.), 0, 1],bits(.5))])
    depth = fixture("depth", """kernel def main(n: U32): F64
  if n == 0
    return 1.0f64
  else
    return main(n - 1)
  end
end
""")
    depth_v = build(depth)
    simulate(tmp, depth_v, [([63],bits(1.)), ([64],None), ([1],bits(1.))])
    with verifier(binary64=True) as review:
        def check(src, image, value, inputs, laws=(), error=None, wasm=None):
            verdict = review(None, "main", [src], laws, (value, inputs), wasm=wasm, verilog=image)
            if error:
                if not verdict.returncode or error not in verdict.stdout or "TENET_ACCEPT" in verdict.stdout:
                    raise SystemExit(f"expected {error}, received {verdict}")
            elif verdict.returncode or verdict.stdout != f"TENET_ACCEPT direct-binary64-verilog {len(laws)}\n":
                raise SystemExit(str(verdict))
            print("synthetic" if error or src != source else "tree", src.name, image.name, verdict.returncode,
                  verdict.stdout.strip(), flush=True)

        check(source, tree, "33153", args, [spec])
        check(mixed, mixed_v, "0.5", ["-9","0","1"])
        check(depth, depth_v, "1", ["63"])
        error = "binary64 Verilog artifact"
        check(depth, depth_v, "1", ["64"], error=error)
        check(add, a, "4", ["2","2"])
        check(mul, m, "4", ["2","2"])
        check(add, m, "4", ["2","2"], error=error)
        check(add, a, "4", ["2","2"], error="binary64 Wasm artifact", wasm=tmp / "tree.wasm")
        for name, old, new in [
            ("opcode", b"ins=72'ha0", b"ins=72'ha1"),
            ("logic", b"state <= ADD", b"state <= PACK"),
            ("memory", b"sp >= 1024", b"sp >= 1000"),
            ("mask", b"WORDS(64'b0", b"WORDS(64'b1"),
            ("payload", b"", b"\n#eval IO.println 1\n"),
        ]:
            bad = tmp / (name + ".v")
            original = a.read_bytes()
            modified = original.replace(old, new, 1) if old else original + new
            if modified == original:
                raise SystemExit("ineffective synthetic mutation " + name)
            bad.write_bytes(modified)
            check(add, bad, "4", ["2","2"], error=error)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="opera-rtl64-") as d:
        main(Path(sys.argv[1]).resolve(strict=True), Path(d))
