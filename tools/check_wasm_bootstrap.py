"""Build the scalar adder with the SATOR writer and review its published bytes."""
from pathlib import Path
import subprocess
import sys
import tempfile

from check_ice40 import WASM
from verify import ROOT, verifier


def main(tenet, tmp):
    sator = tenet.with_name("sator" + tenet.suffix)
    source = ROOT / "examples/adder/ripple.sator"
    law = source.with_name("spec.sator")
    bundle = tmp / "data"
    image = tmp / "ripple.wasm"

    def run(*cmd):
        subprocess.run(cmd, check=True)

    run(sator, "check", ROOT / "opera/wasm.sator")
    run(sator, "build", source, "--entry", "ripple", "--target", "wasm",
        "--verified", "--contract", law, "-o", image)
    run(tenet, "evidence", source, "--contract", law, "--entry", "ripple", "-o", bundle)
    data = image.read_bytes()
    artifact = bundle / "module.wasm"
    if data != artifact.read_bytes():
        raise SystemExit("SATOR and Rust produced different Wasm images")
    print(f"same {len(data)} bytes from SATOR and Rust", flush=True)
    artifact.write_bytes(data)
    with verifier() as verify:
        result = verify(bundle, "ripple", [source], [law])
        if result.returncode or result.stdout != "TENET_ACCEPT scalar 1\n":
            raise SystemExit(result.stdout or "missing verdict")
        print(result.stdout.strip(), flush=True)
    run("node", "-e", WASM, image)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="opera-wasm-") as tmp:
        main(Path(sys.argv[1]).resolve(strict=True), Path(tmp))
