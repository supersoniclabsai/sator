"""Test the freestanding raw binary64 ABI against independent IEEE 754 calculations."""
import argparse
import math
import os
from pathlib import Path
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SPECIAL = ROOT/"tests/native/binary64.sator"
EX = ROOT / "examples"
NAN = 0x7ff8000000000000
MASK = 0xffffffff


def bits(x):
    return NAN if math.isnan(x) else struct.unpack("<Q", struct.pack("<d", x))[0]


def double(n):
    return struct.unpack("<d", struct.pack("<Q", n))[0]


def vectors():
    values = [0, 1 << 63, 1, 0x0010000000000000, bits(-2.75), bits(3.5), bits(1.0000000000000002),
              bits(4294967295.75), bits(4294967296), 0x7fefffffffffffff, bits(math.inf),
              bits(-math.inf), NAN + 41, 0xfff0000000000001]
    pairs = [(a, b, double(a), double(b)) for a, b in zip(values, reversed(values))]
    pairs.extend((bits(x), bits(y), x, y) for x, y in
                 [(0.0, -0.0), (-0.0, 0.0), (1.0, 1.0), (1.5, -3.0), (4.0, 7.75)])
    yield EX/"checked64/tree.sator", "main", [
        ((257, bits(1.0000000000000002)), bits(33153.0)), ((0, NAN), bits(0.0)),
        ((MASK + 1, 0), None), ((0, 1 << 64), None), (("-1", 0), None)]
    yield EX/"arithmetic64/main.sator", "main", [((a, b), bits(x+y)) for a, b, x, y in pairs]
    yield EX/"arithmetic64/main.sator", "quotient", [
        ((bits(1.0), bits(-0.0)), bits(-math.inf)), ((0, 0), NAN), ((1, bits(2.0)), 0),
        ((3, bits(2.0)), 2), ((bits(1.0), bits(3.0)), bits(1/3))]
    yield EX/"decimal64/main.sator", "main", [
        ((a, b), bits((x*1.0000000000000002-y)+(-0.0))) for a, b, x, y in pairs]
    yield EX/"locals64/main.sator", "main", [
        ((a, b), bits(math.sqrt(abs(((x-y)+(x-y))*(x-y))))) for a, b, x, y in pairs]
    yield EX/"extrema64/main.sator", "main", [
        ((a, b), bits(x if x <= y or math.isnan(y) else y)) for a, b, x, y in pairs]
    yield EX/"shifts64/main.sator", "main", [
        ((a, n), (((a & MASK) << (n & 31) | (a & MASK) >> (-n & 31)) ^ (a >> 32)) & MASK)
        for n in (0, 1, 31, 32, 33, MASK) for a in (bits(0.1), bits(0.0), NAN)]
    yield SPECIAL, "ordered", [((a, b), (x == y) + 2*(x != y) + 4*(x < y) + 8*(x > y)
                                 + 16*(x <= y) + 32*(x >= y)) for a, b, x, y in pairs]
    yield SPECIAL, "unpack", [((a,), bits(double(a))) for a in values]
    yield SPECIAL, "clamp", [((a,), int(min(MASK, max(0.0, double(a))))) for a in values]
    yield SPECIAL, "lazy", [((1, bits(5.0)), bits(5.0)), ((2, 0), None), ((0, 0), None)]


def soft_check(opera, tmp, source, target):
    """Exercise round-to-nearest ties, exceptional values and random bit patterns."""
    import random

    program, data = tmp/"soft.exe", tmp/"vectors.bin"
    subprocess.run([opera, "build", source, SPECIAL.with_name("soft64.sator"), "--entry", "test_binary",
                    "--target", target, "-O3", "-o", program], check=True, timeout=90)
    sign = 1 << 63
    edge = [0, 1, 2, 3, (1 << 52) - 1, 1 << 52, (1 << 52) + 1,
            bits(2**-53), bits(0.5), bits(1.0)-1, bits(1.0), bits(1.0)+1,
            bits(2.0), bits(3.0), bits(2**32), bits(2**53), bits(math.inf)-1,
            bits(math.inf), NAN, NAN+5, 0x7ff0000000000001]
    edge += [x|sign for x in edge]
    rng = random.Random(20261220)
    pairs = [(x, y) for x in edge for y in edge]
    pairs.extend((rng.getrandbits(64), rng.getrandbits(64)) for _ in range(8192))
    count = 0
    for start in range(0, len(pairs), 1024):
        inputs, expected = bytearray(), []
        for a, b in pairs[start:start+1024]:
            x, y = double(a), double(b)
            quotient = x/y if y else math.nan if not x or math.isnan(x) else (
                -math.inf if (a ^ b) & sign else math.inf)
            for op, want in [
                (0xa0, bits(x+y)), (0xa1, bits(x-y)), (0xa2, bits(x*y)), (0xa3, bits(quotient)),
                (0x9f, bits(math.sqrt(x) if x >= 0 else math.nan)),
                (0xb8, bits(float(a & MASK))), (0xfc, int(min(MASK, max(0.0, x)))),
                (0x61, int(x == y)), (0x62, int(x != y)), (0x63, int(x < y)),
                (0x64, int(x > y)), (0x65, int(x <= y)), (0x66, int(x >= y)),
            ]:
                inputs.extend(struct.pack("<BQQ", op, a, b))
                expected.append(want)
        data.write_bytes(inputs)
        output = subprocess.check_output([program, "--raw", data], env=dict(os.environ, PATH=""), timeout=60)
        if len(output) != len(expected)*8:
            raise AssertionError("short soft64 output")
        for i, (got,) in enumerate(struct.iter_unpack("<Q", output)):
            if got != expected[i]:
                op, a, b = struct.unpack_from("<BQQ", inputs, i*17)
                raise AssertionError(f"soft64 {op:#x}({a:#x},{b:#x}): {got:#x} != {expected[i]:#x}")
        count += len(expected)
    print(count, "SATOR binary64 reference comparisons passed", flush=True)


def check_fp(opera, tmp, targets):
    count = 0
    for i, (source, entry, tests) in enumerate(vectors()):
        for target in targets:
            path = tmp / f"fp_{i}_{target}.exe"
            if target == "run":
                for args, expected in tests:
                    result = subprocess.run([opera, "run", source, "--entry", entry, "--", *map(str, args)],
                                            capture_output=True, env=dict(os.environ, PATH=""), timeout=60)
                    if expected is None:
                        valid = result.returncode > 0 and not result.stdout
                    else:
                        valid = result.returncode == 0 and result.stdout == f"{expected}\n".encode()
                    if not valid:
                        raise AssertionError((target, source, entry, args, expected, result.returncode, result.stdout))
                    count += 1
                continue
            swift = target == "swift"
            output = path.with_suffix("." + target) if target in ("swift", "c") else path
            subprocess.run([opera, "build", source, "--entry", entry, "--target", target,
                            "-o", output], check=True, timeout=60)
            if target == "c":
                cc = os.environ.get("CC", "gcc" if os.name == "nt" else "cc")
                subprocess.run([cc, "-std=c11", "-Werror", "-Wall", "-Wextra", "-pedantic", "-O2",
                                "-ffp-contract=off", output, "-lm", "-o", path], check=True, timeout=60)
            if swift:
                cache = os.environ.get("SWIFT_MODULECACHE_PATH", str(tmp/"modules"))
                subprocess.run(["swiftc", "-warnings-as-errors", "-module-cache-path", cache,
                                output, "-o", path], check=True, timeout=60)
            for args, expected in tests:
                result = subprocess.run([path, *map(str, args)], capture_output=True,
                                        cwd=tmp, timeout=20, env=dict(os.environ, PATH=""))
                if expected is None:
                    valid = result.returncode == 2 and not result.stdout
                else:
                    valid = result.returncode == 0 and result.stdout == f"{expected}\n".encode()
                if not valid:
                    raise AssertionError((target, source, entry, args, expected, result.returncode, result.stdout))
                count += 1
    print(count, "binary64 CLI cases passed on", ", ".join(targets), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("opera", type=Path)
    cli.add_argument("targets", nargs="+")
    opts = cli.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        check_fp(opts.opera.resolve(), Path(folder), opts.targets)
