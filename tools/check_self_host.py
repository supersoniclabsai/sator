"""Bootstrap twice without Rust, then check the resulting backend with Lean."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from check_ice40 import WASM
from verify import ROOT, verifier


def adder_words(path):
    """Repack the checked bundle's linked ripple schedule for opera/wasm.sator."""
    result, *instructions = path.read_text(encoding="ascii").splitlines()
    words = [6, 3, len(instructions), int(result), 0, *b"ripple", 0, 0, 0]
    tags = "word bit select add sub mul band bor bxor eq ne lt le gt ge".split()
    for line in instructions:
        op, *args = line.split()
        words.extend([tags.index(op), *map(int, args), *([0] * (3 - len(args)))])
    return words


def main(tenet, tmp):
    opera = tenet.with_name("opera" + tenet.suffix)
    compiler = ROOT / "opera/compiler.sator"
    driver = ROOT / "tools/opera.mjs"
    source = ROOT / "examples/adder/ripple.sator"
    law = source.with_name("spec.sator")
    bundle = tmp / "data"

    def run(*args):
        subprocess.run(args, check=True, cwd=tmp, timeout=120)

    run(opera, "check", compiler)
    bad = subprocess.run([opera, "bootstrap", "--verified", "-o", "bad.wasm"],
                         cwd=tmp, capture_output=True, timeout=30)
    if not bad.returncode or (tmp / "bad.wasm").exists():
        raise SystemExit("bootstrap silently accepted --verified")
    run(opera, "bootstrap", "-o", "seed.wasm")
    run("node", driver, "seed.wasm", compiler, "-o", "second.wasm")
    run("node", driver, "second.wasm", compiler, "-o", "third.wasm")
    seed = (tmp / "seed.wasm").read_bytes()
    for stage in ("second", "third"):
        if (tmp / (stage + ".wasm")).read_bytes() != seed:
            raise SystemExit("self-compilation changed compiler bytes")
    print(f"three identical stages, {len(seed)} bytes, SHA-256 {hashlib.sha256(seed).hexdigest()}", flush=True)

    run("node", driver, "third.wasm", ROOT / "opera/wasm.sator", "-o", "backend.wasm")
    run(tenet, "evidence", source, "--contract", law, "--entry", "ripple", "-o", bundle)
    words = adder_words(bundle / "target.ir")
    (tmp / "ripple.json").write_text(json.dumps(words), encoding="ascii")
    run("node", ROOT / "tools/check_self_host.mjs")
    data = (tmp / "ripple.wasm").read_bytes()
    artifact = bundle / "module.wasm"
    if data != artifact.read_bytes():
        raise SystemExit("self-hosted backend differs from the reference adder")
    print(f"ripple: {len(data)} bytes identical to the Rust artifact", flush=True)
    artifact.write_bytes(data)
    with verifier() as review:
        result = review(bundle, "ripple", [source], [law])
        if result.returncode or result.stdout != "TENET_ACCEPT scalar 1\n":
            raise SystemExit(result.stdout or "no Lean verdict for the adder")
        print(result.stdout.strip(), flush=True)
    run("node", "-e", WASM, "ripple.wasm")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="opera-self-host-") as tmp:
        main(Path(sys.argv[1]).resolve(strict=True), Path(tmp))
