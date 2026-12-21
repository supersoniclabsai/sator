"""Route a checked recursive kernel and simulate the unpacked bitstream.

No board constraints. Never retain or program the automatically pinned image.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check_rtl64 import BENCH, END
from verify import ROOT

ROUTE = """
nextpnr-ice40 --hx8k --package ct256 --json tree.json --write placed.json --asc tree.asc --freq 5 --seed 1
icepack tree.asc tree.bin
iceunpack tree.bin decoded.asc
icepack decoded.asc repacked.bin
cmp tree.bin repacked.bin
icebox_vlog -d ct256 -n recovered decoded.asc > raw.v
"""
INSTALL = """
apt-get update -qq
apt-get install -y -qq --no-install-recommends nextpnr-ice40 fpga-icestorm fpga-icestorm-chipdb
"""


def pin_map(placed, decoded):
    # Join top-level bits to SB_IO cells by net ID. Only the physical
    # site is shared with the unpacked image, which has no symbolic names.
    expected = {
        "clk": ("input", 1), "reset": ("input", 1), "start": ("input", 1),
        "arg": ("input", 64), "arg_index": ("output", 6),
        "done": ("output", 1), "trap": ("output", 1), "result": ("output", 64),
    }
    signals = {}
    if placed["ports"].keys() != expected.keys():
        raise SystemExit("unexpected top-level ports")
    for name, (direction, width) in expected.items():
        port = placed["ports"][name]
        if (port["direction"] != direction or len(port["bits"]) != width
                or port.get("offset", 0) or port.get("upto", 0)):
            raise SystemExit(f"wrong direction or range for {name}")
        for i, bit in enumerate(port["bits"]):
            if type(bit) is not int or bit in signals:
                raise SystemExit(f"invalid or duplicate port bit for {name}")
            signals[bit] = (name if width == 1 else f"{name}[{i}]", direction)

    mapping = {}
    for cell in placed["cells"].values():
        if cell["type"] != "SB_IO":
            continue
        bits = cell["connections"]["PACKAGE_PIN"]
        if len(bits) != 1 or type(bits[0]) is not int or bits[0] not in signals:
            raise SystemExit(f"unexpected or repeated PACKAGE_PIN {bits}")
        wire, direction = signals.pop(bits[0])
        bel = cell["attributes"]["NEXTPNR_BEL"]
        loc = re.fullmatch(r"X([0-9]+)/Y([0-9]+)/io([01])", bel)
        if not loc:
            raise SystemExit(f"unsupported iCE40 I/O location {bel}")
        pin = "io_" + "_".join(loc.groups())
        if pin in mapping:
            raise SystemExit(f"duplicate physical pin {pin}")
        port = decoded.get(pin)
        if not port or port["direction"] != direction or len(port["bits"]) != 1:
            raise SystemExit(f"missing or incompatible physical pin {pin} for {wire}")
        mapping[pin] = wire
    if signals or mapping.keys() != decoded.keys():
        raise SystemExit("incomplete or extra I/O connections")
    return mapping


def connect(tmp):
    placed = json.loads((tmp / "placed.json").read_bytes())["modules"]["top"]
    decoded = json.loads((tmp / "decoded.json").read_bytes())["modules"]["recovered"]
    mapping = pin_map(placed, decoded["ports"])
    header = """module st_main(input wire clk,reset,start,input wire [63:0] arg,
output wire [5:0] arg_index,output wire done,trap,output wire [63:0] result);
"""
    ports = ",".join(f".{pin}({wire})" for pin, wire in sorted(mapping.items()))
    (tmp / "ports.v").write_text(header + "recovered unit(" + ports + ");\nendmodule\n")
    print("reconnected", len(mapping), "automatic I/O pins", flush=True)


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
    # IceStorm redeclares registered output ports. Use the Yosys Verilog
    # frontend to normalize those declarations before invoking Icarus.
    run("yosys", "-q", "-p", "read_verilog raw.v; proc; write_json decoded.json; write_verilog -noattr decoded.v")
    connect(tmp)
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
