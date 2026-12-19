"""Check a unified F64 compilation and reject one changed target byte."""
import os
from pathlib import Path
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
    isolated = tmp / "empty-path"
    isolated.mkdir()
    env = dict(os.environ, SATOR_LEAN=lean, PATH=str(isolated), SATOR_RUSTC=str(isolated / "rustc"))

    def run(*cmd):
        subprocess.run(cmd, cwd=tmp, check=True, timeout=180)

    src = ROOT / "examples/checked64/tree.sator"
    host = ROOT / "tools/opera.mjs"
    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    run(sys.executable, ROOT / "tools/assemble_opera.py", "-o", "unified.sator")
    run("node", host, "seed.wasm", "unified.sator", "-o", "unified.wasm")
    run("node", host, "unified.wasm", src, "--entry", "binary64:main", "-o", "tree.wasm")
    run("node", host, "unified.wasm", src, "--binary64", "--" + target, "-o", "original")
    original = (tmp / "original").read_bytes()
    (tmp / "changed").write_bytes(original[:-1] + bytes([original[-1] ^ 1]))
    common = [src, "--unified-wasm", "unified.wasm", "--binary64", "--contract",
              src.with_name("spec.sator"), "--wasm", "tree.wasm", "--result", "33153", "--" + target]

    def review(file, python):
        args = ([sys.executable, ROOT / "tools/verify.py", *common, file, "--arg", "257",
                 "--arg", "1.0000000000000002"] if python else
                [tenet, "verify", *common, file, "--", "257", "1.0000000000000002"])
        return subprocess.run(args, env=env, cwd=tmp, text=True, capture_output=True, timeout=900)

    use_python = target == "ptx"
    good = review("original", use_python)
    marker = ("TENET_ACCEPT unified-direct-binary64-ptx 1" if use_python else
              "Lean replay matched the unified compiler, stage transfers and application Wasm")
    if good.returncode or marker not in good.stdout:
        raise SystemExit(f"unexpected unified target verdict {good}")
    print(target, len(original), good.stdout.strip(), flush=True)
    bad = review("changed", not use_python)
    if (not bad.returncode or "supplied device artifact differs from unified compilation" not in bad.stderr
            or "TENET_ACCEPT" in bad.stdout or "Lean replay matched" in bad.stdout):
        raise SystemExit(f"unexpected synthetic target verdict {bad}")
    print("synthetic", target, "last byte changed", bad.returncode, bad.stderr.strip(), flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="unified-target-") as directory:
        main(Path(directory), Path(sys.argv[1]).resolve(strict=True), sys.argv[2])
