"""Compare the integer Lean model to host arithmetic on synthetic binary64 cases."""
import math
import os
from pathlib import Path
from random import Random
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SIGN = 1 << 63
INF = 0x7ff0000000000000
NAN = 0x7ff8000000000000
OPS = "add sub mul div rem sqrt min max neg abs double decimal word lt eq".split()


def double(n):
    return struct.unpack(">d", n.to_bytes(8, "big"))[0]


def bits(x):
    if math.isnan(x):
        return NAN
    return int.from_bytes(struct.pack(">d", x), "big")


def oracle(a, b, literal):
    x, y = double(a), double(b)
    if y != 0.0:
        quotient = x / y
    elif math.isnan(x) or x == 0.0:
        quotient = math.nan
    else:
        quotient = -math.inf if (a ^ b) & SIGN else math.inf
    remainder = math.fmod(x, y) if y != 0.0 and math.isfinite(x) else math.nan
    vals = [x+y, x-y, x*y, quotient, remainder,
            math.sqrt(x) if x >= 0 else math.nan,
            y if math.isnan(x) else min(x, y), y if math.isnan(x) else max(x, y),
            -x, abs(x), float(a & 0xffffffff), float(literal)]
    word = int(min(max(0., x), 4294967295.))
    return [*map(bits, vals), word, int(x < y), int(x == y)]


def cases():
    edges = [0, 1, 2, 3, (1 << 52)-1, 1 << 52, (1 << 52)+1, INF-1, INF,
             INF+1, NAN, NAN+55, bits(2.**-53), bits(.5), bits(1.), bits(1.)+1,
             bits(1.)+2, bits(2.), bits(2.**32), bits(2.**53)]
    edges += [x | SIGN for x in edges]
    for a in edges:
        for b in edges:
            yield a, b, repr(double(a))
    # Exact decimal midpoints either side of the least subnormal and at one.
    for n in (1, 3, 5, 2**53-1, 2**53+1):
        yield n, 0, f"{n * 5**1075}e-1075"
    for n in (1, 3, 5):
        yield n, 0, f"1.{n*5**53:053d}"
    rng = Random(731)
    for _ in range(4096):
        a, b = rng.getrandbits(64), rng.getrandbits(64)
        yield a, b, repr(double(a))


def main():
    lean = os.environ.get("SATOR_LEAN", "lean")
    rows = list(cases())
    data = "".join(f"{a} {b} {s}\n" for a, b, s in rows)
    with tempfile.TemporaryDirectory() as tmp:
        opts = dict(cwd=ROOT / "proof", env=dict(os.environ, LEAN_PATH=tmp), check=True)
        for module in ("Binary64", "Soft64"):
            subprocess.run([lean, "-DwarningAsError=true", "-o", Path(tmp, module+".olean"),
                            module+".lean"], **opts)
        out = subprocess.run([lean, "-DwarningAsError=true", "--run",
                              ROOT / "verifier/Soft64Test.lean"], **opts,
                             input=data, text=True, stdout=subprocess.PIPE).stdout.splitlines()
    if len(rows) != len(out):
        raise SystemExit(f"expected {len(rows)} rows, received {len(out)}")
    for case, line in zip(rows, out):
        expected = oracle(*case)
        got = list(map(int, line.split()))
        if len(got) != len(expected):
            raise SystemExit(f"invalid result width for {case}")
        for op, actual, ref in zip(OPS, got, expected):
            if actual != ref:
                raise SystemExit(f"synthetic {case} {op}: Lean {actual:#x}, host {ref:#x}")
    print(f"{len(rows)} synthetic binary64 rows, {len(rows)*len(OPS)} comparisons passed")


if __name__ == "__main__":
    main()
