"""Exercise tenet verify --unified-wasm and the independent Python launcher."""
from pathlib import Path
import os
import shutil
import struct
import subprocess
import sys
import tempfile

from verify import ROOT


def main(tmp, tenet, family):
    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    if not lean:
        raise SystemExit("expected Lean")
    empty_path = tmp / "path"
    empty_path.mkdir()
    env = dict(os.environ, PATH=str(empty_path), SATOR_LEAN=lean, SATOR_RUSTC=str(empty_path / "rustc"))

    def run(*cmd):
        subprocess.run(cmd, cwd=tmp, check=True, timeout=180)

    def check(python, *args, marker, reject=False):
        cmd = [sys.executable, ROOT / "tools/verify.py"] if python else [tenet, "verify"]
        p = subprocess.run([*cmd, *args], env=env, cwd=tmp, capture_output=True, text=True, timeout=900)
        if reject:
            if (not p.returncode or marker not in p.stderr or "TENET_ACCEPT" in p.stdout
                    or "Lean replay matched" in p.stdout):
                raise SystemExit(f"expected rejection {marker} but got {p}")
            print("synthetic rejection", p.returncode, marker, flush=True)
        else:
            if (p.returncode or marker not in p.stdout or
                    (not python and "Lean replay matched the unified compiler" not in p.stdout)):
                raise SystemExit(f"unexpected unified verdict {p}")
            print(p.stdout.strip(), flush=True)

    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    run(sys.executable, ROOT / "tools/assemble_opera.py", "-o", "unified.sator")
    host = ROOT / "tools/opera.mjs"
    run("node", host, "seed.wasm", "unified.sator", "-o", "unified.wasm")
    opts = ["--unified-wasm", "unified.wasm", "--wasm", "app.wasm"]
    if family == "scalar":
        src = ROOT / "examples/linked/main.sator"
        law = src.with_name("spec.sator")
        run("node", host, "unified.wasm", src, "--entry", "scalar:main", "-o", "app.wasm")
        check(False, src, *opts, "--contract", law, marker="verified scalar main (1 law, direct Wasm)")
        check(True, src, *opts, "--contract", law, marker="TENET_ACCEPT unified-direct-wasm 1")
        check(False, src, "--contract", law, "--unified-wasm", "unified.wasm", "--wasm", "seed.wasm",
              marker="supplied Wasm differs from unified compilation", reject=True)
        check(True, src, *opts, "--compiler-wasm", "seed.wasm", marker="--unified-wasm requires", reject=True)
    elif family == "binary64":
        src = ROOT / "examples/checked64/tree.sator"
        run("node", host, "unified.wasm", src, "--entry", "binary64:main", "-o", "app.wasm")
        label = [src, *opts, "--binary64", "--contract", src.with_name("spec.sator"), "--result"]
        check(False, *label, "33153", "--", "257", "1.0000000000000002",
              marker="checked binary64 main for this invocation (1 contract, direct Wasm)")
        check(True, *label, "33154", "--arg", "257", "--arg", "1.0000000000000002",
              marker="binary64 result mismatch", reject=True)
        check(False, src, *opts, "--self-host", marker="--unified-wasm requires", reject=True)
    elif family == "kernel":
        src = ROOT / "examples/scan.sator"
        run("node", host, "unified.wasm", src, "--entry", "main", "-o", "app.wasm")
        (tmp / "in.bin").write_bytes(struct.pack("<8I", 3,2,3,5,3,0,0,0))
        (tmp / "good.bin").write_bytes(struct.pack("<5I", 10,3,2,5,10))
        (tmp / "bad.bin").write_bytes(struct.pack("<5I", 10,3,2,6,10))
        frames = [src, *opts, "--kernel", "--replay", "in.bin"]
        print("synthetic mutable scan inputs", flush=True)
        check(True, *frames, "good.bin", marker="TENET_ACCEPT unified-kernel-replay 1")
        check(False, *frames, "bad.bin", marker="kernel result or mutable vector mismatch", reject=True)
    else:
        raise SystemExit("expected scalar, binary64 or kernel")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="unified-review-") as directory:
        main(Path(directory), Path(sys.argv[1]).resolve(strict=True), sys.argv[2])
