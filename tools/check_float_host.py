"""Compile binary64 trees with self-hosted OPERA and verify emitted Wasm."""
from decimal import Decimal, localcontext
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

from check_float_wasm import LOGIC, NODE
from verify import ROOT, verifier


def decimals():
    """Synthetic boundaries, exact ties, subnormal neighbors and seeded decimals."""
    with localcontext() as ctx:
        ctx.prec = 1200
        half = Decimal(2) ** -1075
        tiny = Decimal(10) ** -1100
        points = [Decimal(0), Decimal("0.1"), Decimal("1.0000000000000002"),
                  half - tiny, half, half + tiny, 2 * half, 3 * half, 5 * half,
                  Decimal(2) ** -1022 - half, Decimal(2) ** -1022,
                  Decimal.from_float(sys.float_info.max)]
        for e in [-1022, -101, -1, 0, 1, 52, 53, 64, 128, 1023]:
            base = Decimal(2) ** e
            step = Decimal(2) ** (e - 53)
            points.extend([base + step, base + 3 * step, base - step / 2])
        rng = random.Random(41)
        for _ in range(128):
            points.append(Decimal(rng.randrange(1, 10 ** 35)).scaleb(rng.randint(-365, 270)))
        for point in points:
            text = format(point, "f")
            yield text if "." in text else text + ".0"


def main(tenet, tmp):
    opera = tenet.with_name("opera" + tenet.suffix)
    driver = ROOT / "tools/opera.mjs"
    compiler = ROOT / "opera/compiler.sator"
    second = tmp / "second.wasm"

    def run(*cmd):
        subprocess.run(cmd, cwd=tmp, check=True, timeout=120)

    def fixture(stem, text):
        path = tmp / (stem + ".sator")
        path.write_text(text, encoding="ascii")
        return path

    run(opera, "check", compiler, ROOT / "opera/float.sator")
    run(opera, "bootstrap", "-o", "seed.wasm")
    run("node", driver, "seed.wasm", compiler, "-o", second)

    def compare(src):
        image = tmp / (src.stem + ".wasm")
        reference = tmp / (src.stem + "-rust.wasm")
        run("node", driver, second, src, "--binary64", "-o", image)
        run(opera, "build", src, "--target", "wasm", "-o", reference)
        if image.read_bytes() != reference.read_bytes():
            raise SystemExit(f"{src.name}: different Wasm from SATOR and Rust")
        return image

    values = list(decimals())
    code = "".join(f"kernel def literal{i}(): F64\n  return {value}f64\nend\n"
                   for i, value in enumerate(values))
    image = compare(fixture("decimals", code + "kernel def main(): F64\n  return literal0()\nend\n"))
    # In declaration order each literal is the first f64.const in its
    # function. Check the actual bits separately from the Rust comparison.
    module = image.read_bytes()
    cursor = 0
    for text in values:
        pattern = b"\x44" + struct.pack("<d", float(text)) + b"\x21\x00"
        offset = module.find(pattern, cursor)
        if offset < 0:
            raise SystemExit(f"incorrect literal bits for {text}")
        cursor = offset + len(pattern)
    print(f"{len(values)} synthetic literals: all bits match Python and complete module matches Rust", flush=True)

    for i, expr in enumerate(["x % 2.0f64", "1.0", "x + 1", "9" * 310 + ".0f64"]):
        src = fixture(f"bad{i}", f"kernel def main(x: F64): F64\n  return {expr}\nend\n")
        bad = tmp / f"bad{i}.wasm"
        result = subprocess.run(["node", driver, second, src, "--binary64", "-o", bad],
                                cwd=tmp, capture_output=True, text=True, timeout=30)
        if not result.returncode or bad.exists() or "SATOR rejected" not in result.stderr:
            raise SystemExit(f"invalid synthetic input accepted or unexpected error: {result}")
    print("4 synthetic invalid or unsupported binary64 trees rejected", flush=True)

    tree = ROOT / "examples/checked64/tree.sator"
    law = tree.with_name("spec.sator")
    logic = fixture("logic", LOGIC)
    signed = fixture("signed", "kernel def main(x: F64, y: F64): F64\n  return max(x, y)\nend\n")
    with verifier(binary64=True) as verify:
        for src, specs, inputs in [
            (tree, [law], [(["257", "1.0000000000000002"], "33153")]),
            (logic, [], [(["9", "1", "0"], "1"), (["9", "0", "0"], "1")]),
            (signed, [], [(["-0", "0"], "-0"), (["0", "-0"], "0"), (["NaN", "NaN"], "NaN")]),
        ]:
            image = compare(src)
            bundle = tmp / src.stem
            flags = ["--contract", law] if specs else []
            run(tenet, "evidence", src, "--binary64", *flags, "-o", bundle)
            for args, expected in inputs:
                got = subprocess.check_output(["node", "-e", NODE, image, "main", "double", *args],
                                              text=True, timeout=30).strip()
                if got != expected:
                    raise SystemExit(f"{src.name}: expected {expected}, got {got}")
                result = verify(bundle, "main", [src], specs, (got, args), wasm=image)
                if result.returncode or result.stdout != f"TENET_ACCEPT binary64-wasm {len(specs)}\n":
                    raise SystemExit(result.stdout or "missing binary64 verdict")
                print(src.name if src == tree else "synthetic " + src.name,
                      args, got, result.stdout.strip(), flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="opera-float-host-") as tmp:
        main(Path(sys.argv[1]).resolve(strict=True), Path(tmp))
