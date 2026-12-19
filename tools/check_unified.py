"""Exercise single-module SATOR compilation with only a generic Wasm host."""
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

from verify import ROOT


def main(tmp):
    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    if not lean:
        raise SystemExit("expected Lean")
    empty = tmp / "empty-path"
    empty.mkdir()
    env = dict(os.environ, PATH=str(empty), SATOR_LEAN=lean, SATOR_RUSTC=str(empty / "rustc"))

    def run(*cmd, env=None):
        subprocess.run(cmd, cwd=tmp, env=env, check=True, timeout=900)

    module = tmp / "unified.wasm"
    run(sys.executable, ROOT / "tools/assemble_opera.py", "-o", "unified.sator", env=env)
    run(sys.executable, ROOT / "tools/seed.py", "unified.sator", "-o", module, env=env)
    # No adjacent SATOR readers or writers are available to this host.
    host = tmp / "tools"
    host.mkdir()
    shutil.copyfile(ROOT / "tools/opera.mjs", host / "opera.mjs")
    run("node", "tools/opera.mjs", module, "unified.sator", "-o", "again.wasm")
    if (tmp / "again.wasm").read_bytes() != module.read_bytes():
        raise SystemExit("self-compilation changed the unified module")
    print("single-module compiler regenerated exactly", flush=True)

    def compare(source, name, kind, *options):
        original = ROOT / "examples" / source
        expected = tmp / f"{kind}.wasm"
        actual = tmp / f"checked-{kind}.wasm"
        run("node", "tools/opera.mjs", module, original, "--entry", name, "-o", expected)
        run(sys.executable, ROOT / "tools/compile_sator.py", original, "--unified-wasm", module,
            *options, "-o", actual, env=env)
        if expected.read_bytes() != actual.read_bytes():
            raise SystemExit(f"{kind} differs from checked application")
        print(kind, "identical in isolated Node and Lean", flush=True)

    compare("linked/main.sator", "scalar:main", "linked", "--contract", ROOT / "examples/linked/spec.sator")
    compare("checked64/tree.sator", "binary64:main", "binary64", "--binary64",
            "--contract", ROOT / "examples/checked64/spec.sator", "--arg", "257",
            "--arg", "1.0000000000000002", "--result", "33153")
    (tmp / "scan.in").write_bytes(struct.pack("<8I", 3,2,3,5,3,0,0,0))
    (tmp / "scan.out").write_bytes(struct.pack("<5I", 10,3,2,5,10))
    compare("scan.sator", "main", "synthetic-scan", "--kernel", "--replay", "scan.in", "scan.out")

    for label, name in [("empty", "scalar:"), ("unknown", "invalid:main"), ("wrong", "binary64:main")]:
        result = subprocess.run(["node", "tools/opera.mjs", module, ROOT / "examples/linked/main.sator",
                                 "--entry", name, "-o", label], cwd=tmp, text=True, capture_output=True, timeout=60)
        if not result.returncode or "SATOR rejected input" not in result.stderr or (tmp / label).exists():
            raise SystemExit(f"unexpected synthetic dispatcher verdict {result}")
        print("synthetic rejection", name, result.returncode, result.stderr.strip(), flush=True)

    bad = tmp / "bad.wasm"
    bad.write_bytes(module.read_bytes() + b"\0")
    output = tmp / "wrong.wasm"
    p = subprocess.run([sys.executable, ROOT / "tools/compile_sator.py", ROOT / "examples/linked/main.sator",
                        "--unified-wasm", bad, "-o", output], env=env, cwd=tmp,
                       text=True, capture_output=True, timeout=480)
    if not p.returncode or "compiler replay failed" not in p.stderr or "TENET_ACCEPT" in p.stdout or output.exists():
        raise SystemExit(f"unexpected synthetic compiler verdict {p}")
    print("synthetic damaged compiler", p.returncode, p.stderr.strip(), "output absent", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="opera-unified-") as directory:
        main(Path(directory))
