"""Check the verified adder in WebAssembly, RTL and simulated iCE40 cells.

Run python3 tools/check_ice40.py target/debug/tenet from the repo root.
The independent oracle covers all 512 combinations of the narrow inputs.
"""
from pathlib import Path
import argparse
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BENCH = r"""
module adder_tb;
  reg [31:0] v0, v1, v2;
  wire [31:0] out;
  integer i;
  st_ripple dut(v0, v1, v2, out);
  initial begin
    for (i=0; i<512; i=i+1) begin
      v0 = i[8:5]; v1 = i[4:1]; v2 = i[0]; #1;
      if (out !== (v0 + v1 + v2)) $fatal(1, "input %d, output %d", i, out);
    end
    $display("512/512");
    $finish;
  end
endmodule
"""
WASM = """
const m = new WebAssembly.Instance(new WebAssembly.Module(require('fs').readFileSync(process.argv[1])));
for (let i=0; i<512; i++) {
  const x=i>>5, y=i>>1&15, carry=i&1;
  if (m.exports.ripple(x,y,carry)!==x+y+carry) throw Error('input '+i);
}
console.log('WebAssembly 512/512');
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tenet', type=Path)
    args = parser.parse_args()
    tenet = args.tenet.resolve(strict=True)
    opera = tenet.with_name('opera' + tenet.suffix)
    cells = Path(subprocess.check_output(['yosys-config', '--datdir'], text=True).strip())
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        project = work / 'adder'
        project.mkdir()
        for src in (ROOT / 'examples/adder').glob('*.sator'):
            (project / src.name).write_bytes(src.read_bytes())
        subprocess.run([opera, 'build', project, '--target', 'linux-x64'], check=True)
        subprocess.run([tenet, 'fpga', project, '-o', work / 'gates.v'], check=True)
        subprocess.run(['node', '-e', WASM, project / 'build/adder.wasm'], check=True)
        (work / 'tb.v').write_text(BENCH)
        for label, files in [('RTL', [project / 'build/adder.v']),
                             ('iCE40', [cells / 'ice40/cells_sim.v', 'gates.v'])]:
            subprocess.run(['iverilog', '-g2012', '-DNO_ICE40_DEFAULT_ASSIGNMENTS', '-s',
                            'adder_tb', '-o', 'sim', 'tb.v', *files], check=True, cwd=work)
            out = subprocess.check_output(['vvp', 'sim'], text=True, cwd=work)
            if '512/512' not in out.splitlines():
                raise SystemExit(f'{label} simulation did not finish')
            print(label, 'simulation 512/512')


if __name__ == '__main__':
    main()
