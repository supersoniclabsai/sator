"""Check self-hosted decimal syntax, exact bits and all four portable outputs."""
import argparse
from itertools import product
import json
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tempfile

from check_all_inputs import NODE
from check_elf64 import RUN
from check_float_host import decimals
from check_rtl64 import simulate
from check_soft64 import INF, NAN, SIGN, bits, double
from verify import ROOT, verifier


def devices(tmp, wasm, elf, rtl, container):
    values = [0, SIGN, 1, SIGN+1, (1<<52)-1, 1<<52, bits(1.25), bits(-3.5),
              bits(1.), bits(1.)+1, INF-1, INF, SIGN|INF, INF+1, NAN, NAN+42]
    rows = [([a, b], bits((double(a)*1.0000000000000002 - double(b)*1.) + -0.))
            for a, b in product(values, repeat=2)]
    data = b"".join(struct.pack("<QQ", *args) for args, _ in rows)
    got = subprocess.check_output(["node", "-e", NODE, wasm, "main"], input=data, timeout=30)
    if got != b"".join(struct.pack("<Q", v) for _, v in rows):
        raise SystemExit("synthetic Wasm result differs from host bits")
    print("synthetic Wasm", len(rows), "passed", flush=True)
    simulate(tmp, rtl, rows)
    elf.chmod(0o700)
    (tmp / "cases.json").write_text(json.dumps([[elf.name, args, v] for args, v in rows]))
    if container:
        cmd = ["docker", "run", "--rm", "--pull", "never", "--network", "none",
               "-v", f"{tmp}:/work:ro", "-w", "/work", container, "python3", "-c", RUN]
    elif sys.platform == "linux" and platform.machine() == "x86_64":
        cmd = [sys.executable, "-c", RUN]
    else:
        raise SystemExit("use --linux-container with an x86-64 capable Linux host")
    subprocess.run(cmd, cwd=tmp, check=True, timeout=180)


def check(tmp, tenet, container):
    opera = tenet.with_name("opera" + tenet.suffix)
    host = ROOT / "tools/opera.mjs"
    source = ROOT / "examples/decimal64/main.sator"
    spec = source.with_name("spec.sator")

    def run(*args):
        subprocess.run(args, cwd=tmp, check=True, timeout=240)

    def fixture(name, text):
        path = tmp / (name + ".sator")
        path.write_text(text, encoding="ascii")
        return path

    compiler = tmp / "portable.wasm"
    run(opera, "bootstrap", "-o", "seed.wasm")
    run(sys.executable, ROOT / "tools/assemble_opera.py", "--portable", "-o", "all.sator")
    run("node", host, "seed.wasm", "all.sator", "-o", compiler)

    def emit(path, kind="wasm"):
        out = tmp / (path.stem + "." + kind)
        flags = [] if kind == "wasm" else ["--" + kind]
        run("node", host, compiler, path, "--portable", "--binary64", *flags, "-o", out)
        return out

    # Include the longest permitted raw fraction and a midpoint that
    # rounds up from an odd low word of 0xffffffff to the next high word.
    carry = f"1.{(2**33 - 1) * 5**53:053d}"
    values = [*decimals(), "0." + "0"*1197 + "1", carry]
    for label, template in [("direct", "F64({})"), ("negative", "F64(-{})"), ("suffix", "{}_f64")]:
        code = "".join(f"kernel def literal{i}(): F64\n  return {template.format(v)}\nend\n"
                       for i, v in enumerate(values))
        src = fixture(label, code + "kernel def main(): F64\n  return literal0()\nend\n")
        image = emit(src)
        reference = tmp / (label + "-rust.wasm")
        run(opera, "build", src, "--target", "wasm", "-o", reference)
        data = image.read_bytes()
        if data != reference.read_bytes():
            raise SystemExit("synthetic module differs from Rust for " + label)
        cursor = 0
        for value in values:
            pattern = b"\x44" + struct.pack("<d", float(value))
            pattern += b"\x9a" if label == "negative" else b""
            pattern += b"\x21\x00"
            pos = data.find(pattern, cursor)
            if pos < 0:
                raise SystemExit(f"wrong synthetic bits for {label} {value}")
            cursor = pos + len(pattern)
        print("synthetic", label, len(values), "literals match Python bits and Rust Wasm", flush=True)

    invalid = ["1.0", "F64(1.0 + x)", "F64((1.0))", "F64(--1.0)", "F64(1.)", "F64(.5)",
               "F64(1.0e2)", "1.0_f64x", "1.0__f64", "1.0_F64", "1.0_",
               "F64(" + "9"*310 + ".0)", "0." + "0"*1199 + "_f64"]
    for i, expr in enumerate(invalid):
        src = fixture(f"bad{i}", f"kernel def main(x: F64): F64\n  return {expr}\nend\n")
        out = src.with_suffix(".wasm")
        p = subprocess.run(["node", host, compiler, src, "--portable", "--binary64", "-o", out],
                           cwd=tmp, capture_output=True, text=True, timeout=60)
        if not p.returncode or "SATOR rejected" not in p.stderr or out.exists():
            raise SystemExit(f"unexpected synthetic decimal rejection {i}: {p}")
    print("synthetic invalid decimal inputs rejected without output", len(invalid), flush=True)

    files = [emit(source, kind) for kind in ("wasm", "elf", "ptx", "verilog")]
    got = subprocess.check_output(["node", "-e", NODE, files[0], "main"], cwd=tmp, timeout=60,
                                  input=struct.pack("<dddd", 1., 1., -0., 0.))
    if got != struct.pack("<dd", 2.**-52, -0.):
        raise SystemExit(f"wrong synthetic precision or zero sign: {got.hex()}")
    print("synthetic Wasm returned 2^-52 and -0", got.hex(), flush=True)
    with verifier(portable=True) as review:
        p = review(source, "main", compiler, *files, contracts=[spec])
        if p.returncode or p.stdout != "TENET_ACCEPT portable-binary64-laws 1\n":
            raise SystemExit(f"decimal contract failed: {p}")
        print(p.stdout, end="", flush=True)
        for label, text in [("rounded", spec.read_text().replace("1.0000000000000002", "1.0")),
                            ("positive", spec.read_text().replace("-0.0f64", "0.0f64"))]:
            bad = fixture(label, text)
            p = review(source, "main", compiler, *files, contracts=[bad])
            if not p.returncode or "TENET_ACCEPT" in p.stdout or "--all-inputs requires matching" not in p.stdout:
                raise SystemExit(f"unexpected synthetic contract verdict: {p}")
            print("synthetic", label, "contract rejected", p.returncode, flush=True)
    devices(tmp, files[0], files[1], files[3], container)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tenet", type=Path)
    parser.add_argument("--linux-container")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="decimal64-") as folder:
        check(Path(folder), args.tenet.resolve(strict=True), args.linux_container)
