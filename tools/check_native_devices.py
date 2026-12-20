"""Compare application Wasm with arithmetic references and check device artifacts."""
import argparse
import json
import os
from pathlib import Path
import platform
import random
import shutil
import subprocess
import tempfile

from check_native_kernels import kernel_checks

ROOT = Path(__file__).resolve().parents[1]
TEST = ROOT / "tests/native"
ADDER = ROOT / "examples/adder/ripple.sator"
TREE = ROOT / "examples/checked64/tree.sator"
SHARE = TEST / "share.sator"
MASK = (1 << 32) - 1


def shared(x, y, z, q):
    value = (x * (y + z)) & MASK
    rotate = ((value << 13) | (value >> 19)) & MASK
    return (rotate ^ (value + y) if q else (y - value) ^ (value >> 1)) & MASK


def masks(x, y):
    x, y = x & 15, y & 15
    a, b = (x + y) & 15, (x * y) & 15
    return ((a & y) ^ (b | x) if x <= 12 else (b >> 1) + (a << 2)) & 15


def cases():
    rng = random.Random(42)
    ripple = [([a, b, c], a+b+c) for a in range(16) for b in range(16) for c in range(2)]
    narrow = [([a, b], masks(a, b)) for a in range(16) for b in range(16)]
    many = [([rng.getrandbits(32) for _ in range(3)] + [i & 1]) for i in range(1024)]
    many.extend([[0, 0, 0, 0], [MASK, MASK, MASK, 1], [1, 2, 3, 1]])
    high = [([x | 0xfffffff0, y | 0x80, c | 0xa0], total) for (x, y, c), total in ripple]
    yield ADDER, "ripple", ripple + high
    yield ROOT/"examples/linked/main.sator", "main", [
        ([x | 0x80000000, y | 0xf00, c], (1 + total) & 15) for (x, y, c), total in ripple]
    yield SHARE, "masks", narrow + [([MASK, MASK], masks(MASK, MASK))]
    yield SHARE, "shared", [(v, shared(*v)) for v in many] + [([1, 2, 3, 2], None)]
    yield TREE, "main", [([n, 1.0000000000000002], n*(n+1)//2) for n in (0, 1, 31, 257)]


def check_devices(opera, tmp):
    def build(source, entry, target, level):
        dest = tmp/f"{source.parent.name}-{entry}{level}.{target}"
        subprocess.run([opera, "build", source, "--entry", entry, "--target", target,
                        f"-O{level}", "-o", dest], check=True, timeout=90)
        return dest
    modules = []
    for source, entry, tests in cases():
        for level in range(4):
            path = build(source, entry, "wasm", level)
            modules.append(dict(name=entry, bytes=list(path.read_bytes()), tests=tests))
        if entry in ("ripple", "shared") and len(modules[-1]["bytes"]) >= len(modules[-4]["bytes"]):
            raise AssertionError(f"{entry}: expected compact Wasm")
        if source == ADDER and len(modules[-1]["bytes"]) >= len(modules[-2]["bytes"]):
            raise AssertionError("ripple specialization did not simplify the adder")
        if source not in (ADDER, TREE):
            continue
        ptx = build(source, entry, "ptx", 3)
        rtl = build(source, entry, "verilog", 3)
        if ".visible .entry" not in ptx.read_text() or "module st_" + entry not in rtl.read_text():
            raise AssertionError(f"invalid device output for {entry}")
        if source == TREE:
            runtime = (ROOT/"opera/fpu64.v").read_bytes() + (ROOT/"opera/rtl64.v").read_bytes()
            if not rtl.read_bytes().endswith(runtime):
                raise AssertionError("missing binary64 RTL runtime")
        if shutil.which("ptxas"):
            subprocess.run(["ptxas", "-arch=sm_75", ptx, "-o", ptx.with_suffix(".cubin")], check=True)
        if shutil.which("iverilog"):
            subprocess.run(["iverilog", "-g2012", "-tnull", "-s", "st_" + entry, rtl], check=True)
    kernel_checks(opera, build, modules)
    data = tmp / "inputs.json"
    data.write_text(json.dumps(modules, separators=(",", ":")))
    engines = []
    if platform.system() == "Darwin":
        cache = os.environ.get("SWIFT_MODULECACHE_PATH", str(tmp/"modules"))
        binary = tmp/"javascriptcore"
        subprocess.run(["swiftc", "-warnings-as-errors", "-module-cache-path", cache,
                        TEST/"wasm.swift", "-o", binary], check=True)
        engines.append([binary])
    if shutil.which("node"):
        engines.append(["node"])
    if not engines:
        raise RuntimeError("Wasm tests need Node or JavaScriptCore")
    expected = sum(len(x["tests"]) for x in modules)
    for engine in engines:
        result = subprocess.check_output([*engine, TEST/"wasm.js", data], timeout=90)
        if int(result) != expected:
            raise AssertionError(f"incomplete Wasm exercise {result!r}")
        print(Path(engine[0]).name, expected, "scalar, kernel and binary64 Wasm cases passed", flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("opera", type=Path)
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        check_devices(args.opera.resolve(), Path(folder))
