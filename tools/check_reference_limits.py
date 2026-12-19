"""Synthetic boundary cases for total operation count and F64 ordering."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from check_all_inputs import NODE
from verify import ROOT, verifier


def balanced(n):
    if n == 0:
        return "y"
    half = (n - 1) // 2
    return "(" + balanced(half) + " + " + balanced(n - half - 1) + ")"


def check(tmp, tenet):
    def run(*cmd):
        subprocess.run(cmd, cwd=tmp, check=True, timeout=180)

    compiler = tmp / "portable.wasm"
    host = ROOT / "tools/opera.mjs"
    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    run(sys.executable, ROOT / "tools/assemble_opera.py", "--portable", "-o", "portable.sator")
    run("node", host, "seed.wasm", "portable.sator", "-o", compiler)

    def source(label, expression):
        path = tmp / (label + ".sator")
        path.write_text("kernel def main(x: F64, y: F64): F64\n  return " + expression + "\nend\n")
        return path

    def emit(path):
        files = []
        for flag in ("wasm", "elf", "ptx", "verilog"):
            outfile = path.with_suffix("." + flag)
            flags = [] if flag == "wasm" else ["--" + flag]
            run("node", host, compiler, path, "--portable", "--binary64", *flags, "-o", outfile)
            files.append(outfile)
        return files

    with verifier(portable=True) as review:
        def verify(path, ref, files, allowed):
            p = review(path, "main", compiler, *files, reference=ref)
            if allowed:
                if p.returncode or p.stdout != "TENET_ACCEPT portable-binary64-reference 0\n":
                    raise SystemExit(f"unexpected positive verdict {p}")
            elif not p.returncode or "mismatched F64 reference" not in p.stdout or "TENET_ACCEPT" in p.stdout:
                raise SystemExit(f"unexpected negative verdict {p}")
            print("synthetic", path.name, ref.name, "accepted" if allowed else "rejected", p.returncode, flush=True)

        for n in (120, 121):
            src = source("balanced" + str(n), balanced(n))
            files = emit(src)
            got = subprocess.check_output(["node", "-e", NODE, files[0], "main"],
                                          input=struct.pack("<dd", 7.0, 1.0), timeout=60)
            if got != struct.pack("<d", float(n + 1)):
                raise SystemExit("unexpected synthetic tree value")
            print("synthetic balanced Wasm returned", n + 1, flush=True)
            verify(src, src, files, n == 120)

        left = source("left", "(x + y) + 1.0f64")
        right = source("right", "x + (y + 1.0f64)")
        files = emit(right)
        verify(right, right, files, True)
        verify(right, left, files, False)
        extra = source("extra", "x + (y + 1.0f64)")
        extra.write_text(extra.read_text() + left.read_text().replace("main(", "unused("))
        verify(right, extra, files, False)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="reference-limits-") as folder:
        check(Path(folder), Path(sys.argv[1]).resolve(strict=True))
