"""Check an independent arithmetic specification and swap valid F64 artifacts."""
import argparse
from itertools import product
import json
import math
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tempfile

from check_all_inputs import NODE
from check_elf64 import RUN
from check_rtl64 import simulate
from check_soft64 import bits, double, SIGN, INF, NAN
from verify import ROOT, verifier


def check(tmp, tenet, container):
    def run(*args):
        subprocess.run(args, check=True, cwd=tmp, timeout=1200)

    src = ROOT / "examples/formula64/main.sator"
    spec = src.with_name("reference.sator")
    out = tmp / "app"
    options = ["--binary64", "--all-inputs", "--reference", spec]
    run(sys.executable, ROOT / "tools/compile_sator.py", src, *options, "--from-source",
        "--all-targets", "-o", out)
    compiler = out / "portable.wasm"
    files = [out / ("app." + ext) for ext in ("wasm", "elf", "ptx", "v")]
    run(tenet, "verify", src, *options, "--unified-wasm", compiler, "--wasm", files[0],
        "--all-targets", *files[1:])

    def fixture(label, body):
        path = tmp / (label + ".sator")
        path.write_text("kernel def main(x: F64, y: F64): F64\n  return " + body + "\nend\n")
        return path

    def compile_set(source):
        artifacts = []
        for flag in ("wasm", "elf", "ptx", "verilog"):
            image = tmp / (source.stem + "." + flag)
            flags = [] if flag == "wasm" else ["--" + flag]
            run("node", ROOT / "tools/opera.mjs", compiler, source, "--portable", "--binary64",
                *flags, "-o", image)
            artifacts.append(image)
        return artifacts

    # Synthetic replacement is independently valid under its own specification.
    changed = fixture("changed", "(x + y) * (y - x)")
    replacement = compile_set(changed)
    nested = fixture("nested", "sqrt(abs(y - (x * (x + y)))) / -(2.0f64 + 1.0f64)")
    deep = compile_set(nested)
    unsupported = fixture("call", "helper(x, y)")
    unsupported.write_text(unsupported.read_text() + src.read_text().replace("main(", "helper("))
    call = compile_set(unsupported)
    with verifier(portable=True) as review:
        def inspect(source, reference, artifacts, label, accept=False):
            p = review(source, "main", compiler, *artifacts, reference=reference)
            if accept:
                if p.returncode or p.stdout != "TENET_ACCEPT portable-binary64-reference 0\n":
                    raise SystemExit(f"missing reference verdict for {label}: {p}")
            elif not p.returncode or "mismatched F64 reference" not in p.stdout or "TENET_ACCEPT" in p.stdout:
                raise SystemExit(f"unexpected reference verdict for {label}: {p}")
            print("synthetic", label, "accepted" if accept else "rejected", p.returncode, flush=True)

        inspect(changed, changed, replacement, "alternate program", True)
        inspect(nested, nested, deep, "nested arithmetic", True)
        inspect(src, changed, files, "changed specification")
        inspect(changed, spec, replacement, "consistent replacement against original specification")
        inspect(src, spec, replacement, "valid artifacts for different tree")
        inspect(unsupported, unsupported, call, "unsupported helper call")
        for i, image in enumerate(files):
            hybrid = files.copy()
            hybrid[i] = replacement[i]
            inspect(src, spec, hybrid, "swapped " + image.name)

    values = [0, SIGN, 1, SIGN + 1, (1 << 52) - 1, 1 << 52, bits(1.25), bits(-3.5),
              bits(1.0), bits(1.0) + 1, INF - 1, INF, SIGN | INF, INF + 1, NAN, NAN + 42]
    pairs = list(product(values, repeat=2))
    payload = b"".join(struct.pack("<QQ", a, b) for a, b in pairs)
    commands = []
    for (wasm, elf, _, rtl), compute in [
        (files, lambda x, y: (x + y) * (x - y)),
        (deep, lambda x, y: math.sqrt(abs(y - (x * (x + y)))) / -3.0),
    ]:
        rows = [([a, b], bits(compute(double(a), double(b)))) for a, b in pairs]
        data = subprocess.check_output(["node", "-e", NODE, wasm, "main"], input=payload, timeout=60)
        if data != b"".join(struct.pack("<Q", z) for _, z in rows):
            raise SystemExit(f"wrong synthetic Wasm output for {wasm.name}")
        print(wasm.name, len(rows), "synthetic Wasm pairs passed", flush=True)
        simulate(tmp, rtl, rows)
        elf.chmod(0o700)
        commands.extend((str(elf.relative_to(tmp)), args, z) for args, z in rows)
    (tmp / "cases.json").write_text(json.dumps(commands))
    if container:
        run("docker", "run", "--rm", "--pull", "never", "--network", "none", "-v",
            f"{tmp}:/work:ro", "-w", "/work", container, "python3", "-c", RUN)
    elif sys.platform == "linux" and platform.machine() == "x86_64":
        run(sys.executable, "-c", RUN)
    else:
        raise SystemExit("use --linux-container with an x86-64 capable Linux host")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("tenet", type=Path)
    parser.add_argument("--linux-container")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="reference64-") as folder:
        check(Path(folder), args.tenet.resolve(strict=True), args.linux_container)
