"""Build a synthetic boundary case and check the first unsupported length."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from check_all_inputs import NODE
from verify import ROOT


def main(tmp, tenet):
    def synthetic(length):
        source = tmp / f"sum{length}.sator"
        source.write_text("kernel def main(x: F64, y: F64): F64\n  return x" + " + y" * length + "\nend\n")
        return source

    accepted, rejected = synthetic(120), synthetic(121)
    target = tmp / "out"
    p = subprocess.run([sys.executable, ROOT / "tools/compile_sator.py", accepted, "--from-source",
                        "--all-targets", "--binary64", "--all-inputs", "-o", target],
                       cwd=tmp, capture_output=True, text=True, timeout=1200)
    if p.returncode or not p.stdout.startswith("TENET_ACCEPT portable-binary64-all-inputs 0\n"):
        raise SystemExit(f"missing synthetic 120-step verdict {p}")
    print("synthetic 120-step round trip", p.stdout, end="", flush=True)
    for name in ("portable.wasm", "app.wasm", "app.elf", "app.ptx", "app.v"):
        if not (target / name).stat().st_size:
            raise SystemExit("empty output " + name)
    other = tmp / "other.wasm"
    subprocess.run(["node", ROOT / "tools/opera.mjs", target / "portable.wasm", rejected,
                    "--portable", "--binary64", "-o", other], check=True, cwd=tmp, timeout=120)
    for length, image in [(120, target / "app.wasm"), (121, other)]:
        data = subprocess.check_output(["node", "-e", NODE, image, "main"], cwd=tmp,
                                       input=struct.pack("<dd", 0.0, 1.0), timeout=60)
        if data != struct.pack("<d", float(length)):
            raise SystemExit("unexpected synthetic addition count")
        print("synthetic Wasm returned", length, flush=True)
    p = subprocess.run([tenet, "verify", rejected, "--binary64", "--all-inputs", "--wasm", other],
                       cwd=tmp, capture_output=True, text=True, timeout=600)
    if not p.returncode or "expected a matching F64 Wasm entry" not in p.stderr or "verified" in p.stdout:
        raise SystemExit(f"unexpected 121-step verdict {p}")
    print("synthetic 121-step rejection", p.returncode, flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="chain-limits-") as folder:
        main(Path(folder), Path(sys.argv[1]).resolve(strict=True))
