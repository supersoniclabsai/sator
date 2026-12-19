"""Route a checked recursive kernel and simulate the unpacked bitstream.

No board constraints. Never retain or program the automatically pinned image.
"""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check_rtl64 import BENCH, END
from verify import ROOT

ROUTE = """
nextpnr-ice40 --hx8k --package ct256 --json tree.json --asc tree.asc --freq 5 --seed 1
icepack tree.asc tree.bin
iceunpack tree.bin decoded.asc
icepack decoded.asc repacked.bin
cmp tree.bin repacked.bin
icebox_vlog -d ct256 -l -L -n pins tree.asc > named.v
icebox_vlog -d ct256 -l -n recovered decoded.asc > raw.v
"""
INSTALL = """
apt-get update -qq
apt-get install -y -qq --no-install-recommends nextpnr-ice40 fpga-icestorm fpga-icestorm-chipdb
"""


def connect(tmp):
    # The bitstream discards symbolic names. Only use the placement file
    # to reconnect physical port numbers to the testbench. All logic and
    # interconnect come from decoded.asc, with no .sym annotations.
    mapping = re.findall(r'^wire \\_(\w+(?:\[\d+\])?)\$SB_IO_(?:IN|OUT)_? = (pin_\w+);$',
                         (tmp / "named.v").read_text(), re.M)
    expected = {"clk", "reset", "start", "done", "trap"}
    for name, n in [("arg", 64), ("arg_index", 6), ("result", 64)]:
        expected.update(f"{name}[{i}]" for i in range(n))
    pins = {pin for _, pin in mapping}
    if len(pins) != len(mapping) or len(pins) != len(expected) or {w for w, _ in mapping} != expected:
        raise SystemExit("missing or ambiguous pin assignments")
    header = """module st_main(input wire clk,reset,start,input wire [63:0] arg,
output wire [5:0] arg_index,output wire done,trap,output wire [63:0] result);
"""
    ports = ",".join(f".{pin}({wire})" for wire, pin in mapping)
    (tmp / "ports.v").write_text(header + "recovered unit(" + ports + ");\nendmodule\n")
    print("reconnected", len(pins), "automatic I/O pins", flush=True)


def main(tmp, container):
    def run(*cmd):
        subprocess.run(cmd, cwd=tmp, check=True, timeout=600)

    source = ROOT / "examples/checked64/tree.sator"
    run(sys.executable, ROOT / "tools/compile_sator.py", source, "--binary64", "--verilog",
        "--contract", source.with_name("spec.sator"), "--arg", "257", "--arg", "1.0000000000000002",
        "--result", "33153", "-o", "tree.v")
    run("yosys", "-q", "-p", "read_verilog tree.v; synth_ice40 -top st_main -json tree.json; check -assert")
    if container:
        run("docker", "run", "--rm", "--pull", "never", "-v", f"{tmp}:/work", "-w", "/work",
            container, "sh", "-ex", "-c", INSTALL + ROUTE)
    else:
        run("sh", "-ex", "-c", ROUTE)
    size = (tmp / "tree.bin").stat().st_size
    if not size:
        raise SystemExit("empty bitstream")
    print(size, "bytes identical after unpacking and repacking", flush=True)
    connect(tmp)
    # IceStorm redeclares registered output ports. Use the Yosys Verilog
    # frontend to normalize those declarations before invoking Icarus.
    run("yosys", "-q", "-p", "read_verilog raw.v; proc; write_verilog -noattr decoded.v")
    cells = Path(subprocess.check_output(["yosys-config", "--datdir"], text=True).strip())
    (tmp / "test.v").write_text(BENCH + """
    args[0]=257; args[1]=64'h3ff0000000000001;
    check(0,64'h40e0302000000000);
    $display("decoded tree result 33153 in %0d cycles",cycles);
""" + END)
    run("iverilog", "-g2012", "-DNO_ICE40_DEFAULT_ASSIGNMENTS", "-s", "test", "-o", "sim",
        cells / "ice40/cells_sim.v", "decoded.v", "ports.v", "test.v")
    p = subprocess.run(["vvp", "sim"], cwd=tmp, text=True, capture_output=True, timeout=600)
    print(p.stdout, end="")
    if p.returncode or "passed 1" not in p.stdout.splitlines():
        raise SystemExit(p.stderr or "decoded circuit simulation failed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linux-container", help="local Debian image for nextpnr and IceStorm")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="sator-route-") as d:
        main(Path(d).resolve(), args.linux_container)
