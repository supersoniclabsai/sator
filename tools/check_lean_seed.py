"""Start with SATOR source and Lean, no existing compiler, Rust or Node on PATH."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from verify import ROOT


def main(opera, tmp):
    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    node = shutil.which("node")
    if not lean or not node:
        raise SystemExit("expected Lean and Node")
    empty = tmp / "empty"
    empty.mkdir()
    env = dict(os.environ, PATH=str(empty), SATOR_LEAN=lean,
               SATOR_RUSTC=str(empty / "rustc"), PYTHONDONTWRITEBYTECODE="1")
    for file in ["tools/seed.py", "tools/verify.py", "lean-toolchain", "verifier/SeedMain.lean",
                 "opera/compiler.sator"]:
        (tmp / file).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / file, tmp / file)
    (tmp / "proof").mkdir()
    for file in (ROOT / "proof").glob("*.lean"):
        shutil.copyfile(file, tmp / "proof" / file.name)

    def run(*cmd):
        return subprocess.run(cmd, cwd=tmp, env=env, capture_output=True, text=True, timeout=360)

    def build(path, output):
        result = run(sys.executable, "tools/seed.py", path, "-o", output)
        if result.returncode or not output.is_file():
            raise SystemExit(result.stderr or result.stdout or "missing seed")
        print(result.stdout.strip(), flush=True)
        return output.read_bytes()

    src = tmp / "opera/compiler.sator"
    first = tmp / "first.wasm"
    if list(tmp.rglob("*.wasm")) or list(tmp.rglob("*.rs")) or list(tmp.rglob("*.olean")):
        raise SystemExit("unclean compiler workspace")
    data = build(src, first)
    print("seed generated with empty PATH and no prior Wasm, Rust or compiled Lean modules", flush=True)
    again = run(sys.executable, "tools/seed.py", src, "-o", first)
    if not again.returncode or "output already exists" not in again.stderr or first.read_bytes() != data:
        raise SystemExit("existing compiler was not protected")

    # Node is used only after generation. Ask the new compiler to compile
    # its source again, then compare against the independent Rust seed.
    shutil.copyfile(ROOT / "tools/opera.mjs", tmp / "tools/opera.mjs")
    second = tmp / "second.wasm"
    compiled = run(node, "tools/opera.mjs", first, src, "-o", second)
    if compiled.returncode or data != second.read_bytes():
        raise SystemExit(compiled.stderr or "self-compilation differs")
    reference = tmp / "rust.wasm"
    subprocess.run([opera, "bootstrap", "-o", reference], check=True, timeout=120)
    if data != reference.read_bytes():
        raise SystemExit("Rust bootstrap differs")
    print("Lean, Node self-compilation and Rust bootstrap match", len(data), "bytes", flush=True)

    # A synthetic compiler that emits a bad magic byte cannot publish a seed.
    broken = tmp / "broken.sator"
    broken.write_bytes(src.read_bytes().replace(b"put(out, 0x61)", b"put(out, 0x62)"))
    bad = tmp / "bad.wasm"
    rejection = run(sys.executable, "tools/seed.py", broken, "-o", bad)
    if not rejection.returncode or "kernel Wasm artifact mismatch" not in rejection.stderr or bad.exists():
        raise SystemExit(rejection.stderr or "bad compiler published")
    print("synthetic bad compiler", rejection.returncode, rejection.stderr.strip(), "output absent")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        main(Path(sys.argv[1]).resolve(), Path(directory))
