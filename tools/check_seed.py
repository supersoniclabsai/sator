"""Check the publication boundary of the standalone compiler seed."""
from pathlib import Path
import subprocess
import sys
import tempfile

from verify import ROOT


def main(opera, tmp):
    original = ROOT / "opera/compiler.sator"
    output = tmp / "compiler.wasm"

    def bootstrap(*args):
        return subprocess.run([opera, "bootstrap", "--verified", *args, "-o", output],
                              capture_output=True, text=True, cwd=tmp, timeout=300)

    def reject(label, reason, *args):
        failed = bootstrap(*args)
        if not failed.returncode or reason not in failed.stderr or output.exists():
            raise SystemExit(f"{label}: unexpected publication or error: {failed}")
        print(label, failed.returncode, failed.stderr.strip(), "output absent", flush=True)

    reject("missing reviewer source", "usage: opera bootstrap")
    changed = tmp / "altered.sator"
    changed.write_bytes(original.read_bytes().replace(b"h * 31", b"h * 29"))
    reject("synthetic altered source", "kernel Wasm artifact mismatch", changed)

    result = bootstrap(original)
    count = original.read_bytes().count(b"kernel def ")
    if result.returncode or not result.stdout.startswith(
            f"checked kernel compile ({count} functions, exact Wasm translation)\n"):
        raise SystemExit(f"no independent seed verdict: {result}")
    print(result.stdout.strip(), flush=True)
    second = tmp / "second.wasm"
    subprocess.run(["node", ROOT / "tools/opera.mjs", output, original, "-o", second],
                   check=True, timeout=120)
    if output.read_bytes() != second.read_bytes():
        raise SystemExit("recompilation differs from verified seed")
    print("identical after self-compilation", output.stat().st_size, "bytes", flush=True)
    subprocess.run(["node", ROOT / "tools/check_kernel_memory.mjs", second],
                   check=True, timeout=120)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        main(Path(sys.argv[1]).resolve(), Path(directory))
