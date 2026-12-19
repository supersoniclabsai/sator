"""Exercise all-input binary64 chains and refuse changes at intermediate steps."""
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
    host = ROOT / "tools/opera.mjs"
    src = ROOT / "examples/chain64/main.sator"
    compiler = tmp / "portable.wasm"

    def run(*args):
        subprocess.run(args, check=True, cwd=tmp, timeout=900)

    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    run(sys.executable, ROOT / "tools/assemble_opera.py", "--portable", "-o", "portable.sator")
    run("node", host, "seed.wasm", "portable.sator", "-o", compiler)

    def compile_set(source, entry, label):
        files = []
        for suffix in ("wasm", "elf", "ptx", "verilog"):
            out = tmp / (label + "." + suffix)
            opts = [] if suffix == "wasm" else ["--" + suffix]
            run("node", host, compiler, source, "--portable", "--binary64", *opts, "--entry", entry, "-o", out)
            files.append(out)
        return files

    values = [0, SIGN, 1, SIGN + 1, (1 << 52) - 1, 1 << 52, bits(1.25), bits(-3.5),
              bits(1.0), bits(1.0) + 1, INF - 1, INF, SIGN | INF, INF + 1, NAN, NAN + 42]
    pairs = list(product(values, repeat=2))
    payload = b"".join(struct.pack("<QQ", a, b) for a, b in pairs)
    functions = {
        "main": lambda x, y: math.sqrt(abs((x - y) * 2.0)),
        "residual": lambda x, y: -((x * y + x) / 3.0),
        "scaled": lambda x, y: (x * 1.0000000000000002 - x) * 4503599627370496.0 + y,
    }
    commands = []
    with verifier(portable=True) as review:
        def verify(source, entry, files, *, reject=False):
            p = review(source, entry, compiler, *files)
            if reject:
                if (not p.returncode or "unsupported F64 entry or mismatched portable compiler" not in p.stdout
                        or "TENET_ACCEPT" in p.stdout):
                    raise SystemExit(f"unexpected chain verdict {p}")
                print("synthetic rejection", source.name, [f.name for f in files], p.returncode, flush=True)
            elif p.returncode or p.stdout != "TENET_ACCEPT portable-binary64-all-inputs 0\n":
                raise SystemExit(f"missing all-input chain verdict {p}")
            else:
                print("universal chain accepted", source.name, entry, flush=True)

        for name, reference in functions.items():
            files = compile_set(src, name, name)
            verify(src, name, files)
            wasm, elf, ptx, rtl = files
            rows = [([a, b], bits(reference(double(a), double(b)))) for a, b in pairs]
            data = subprocess.check_output(["node", "-e", NODE, wasm, name], input=payload, timeout=60)
            if data != b"".join(struct.pack("<Q", value) for _, value in rows):
                raise SystemExit(f"unexpected Wasm execution for {name}")
            print(name, len(rows), "synthetic Wasm pairs passed", flush=True)
            elf.chmod(0o700)
            commands.extend((elf.name, args, value) for args, value in rows)
            if name == "main":
                simulate(tmp, rtl, rows)
                original = files

        # A valid compiler, universal translation and four matching artifacts
        # for the wrong intermediate literal must not authorize this source.
        changed = tmp / "changed.sator"
        changed.write_text(src.read_text().replace("* 2.0f64", "* 3.0f64"))
        other = compile_set(changed, "main", "changed")
        verify(changed, "main", other)
        verify(src, "main", other, reject=True)
        for i in range(4):
            swapped = original.copy()
            swapped[i] = other[i]
            verify(src, "main", swapped, reject=True)

        tree = tmp / "tree.sator"
        tree.write_text("kernel def main(x: F64, y: F64): F64\n  return x + (x * y)\nend\n")
        verify(tree, "main", compile_set(tree, "main", "tree"), reject=True)

    (tmp / "cases.json").write_text(json.dumps(commands))
    if container:
        run("docker", "run", "--rm", "--pull", "never", "--network", "none", "-v",
            f"{tmp}:/work:ro", "-w", "/work", container, "python3", "-c", RUN)
    elif sys.platform == "linux" and platform.machine() == "x86_64":
        run(sys.executable, "-c", RUN)
    else:
        raise SystemExit("use --linux-container with an x86-64 capable Linux host")
    run(tenet, "verify", src, "--binary64", "--all-inputs", "--unified-wasm", compiler,
        "--wasm", original[0], "--all-targets", *original[1:])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("tenet", type=Path)
    parser.add_argument("--linux-container")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="chain64-") as folder:
        check(Path(folder), args.tenet.resolve(strict=True), args.linux_container)
