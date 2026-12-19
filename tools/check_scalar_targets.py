"""Swap two scalar outputs built by one unified compiler. Neither is malformed."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

from verify import ROOT


def main(tmp, tenet, target):
    if target not in ("elf", "ptx", "verilog"):
        raise SystemExit("expected elf, ptx or verilog")
    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    if not lean:
        raise SystemExit("expected Lean")
    empty = tmp / "empty-path"
    empty.mkdir()
    env = dict(os.environ, SATOR_LEAN=lean, PATH=str(empty), SATOR_RUSTC=str(empty / "rustc"))

    def run(*args):
        subprocess.run(args, cwd=tmp, check=True, timeout=180)

    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    run(sys.executable, ROOT / "tools/assemble_opera.py", "-o", "unified.sator")
    host = ROOT / "tools/opera.mjs"
    run("node", host, "seed.wasm", "unified.sator", "-o", "unified.wasm")
    for n in (1, 2):
        src = tmp / f"app{n}.sator"
        src.write_text(f"def main(x: U4): U4\n  x + {n}\nend\n")
        (tmp / f"spec{n}.sator").write_text(f"law expected(x: U4)\n  main(x) == x + {n}\nend\n")
        run("node", host, "unified.wasm", src, "--entry", "scalar:main", "-o", f"{n}.wasm")
        run("node", host, "unified.wasm", src, "--" + target, "-o", f"{n}.out")

    def review(n, file, python):
        cmd = [sys.executable, ROOT / "tools/verify.py"] if python else [tenet, "verify"]
        result = subprocess.run([*cmd, f"app{n}.sator", "--contract", f"spec{n}.sator",
                                 "--unified-wasm", "unified.wasm", "--wasm", f"{n}.wasm",
                                 "--" + target, f"{file}.out"], cwd=tmp, env=env,
                                timeout=900, capture_output=True, text=True)
        print("synthetic", target, n, file, result.returncode, result.stdout.strip(),
              result.stderr.strip(), flush=True)
        if n == file:
            marker = (f"TENET_ACCEPT unified-direct-{target} 1" if python else
                      "Lean replay matched the unified compiler, stage transfers and application Wasm")
            if result.returncode or marker not in result.stdout:
                raise SystemExit(f"missing scalar target verdict {result}")
        elif (not result.returncode or "supplied device artifact differs from unified compilation"
              not in result.stderr or "TENET_ACCEPT" in result.stdout or "Lean replay matched" in result.stdout):
            raise SystemExit(f"expected rejection of a valid target for the wrong source {result}")

    review(1, 1, False)
    review(2, 2, True)
    review(1, 2, target == "ptx")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="scalar-target-") as root:
        main(Path(root), Path(sys.argv[1]).resolve(strict=True), sys.argv[2])
