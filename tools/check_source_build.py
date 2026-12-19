"""Rebuild OPERA and the complete application from a source-only tree."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from verify import ROOT


def main(tmp, family):
    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    if not lean:
        raise SystemExit("expected Lean")
    for pattern in ("lean-toolchain", "tools/compile_sator.py", "tools/verify.py",
                    "proof/*.lean", "verifier/*.lean", "opera/*.sator", "opera/*.v"):
        for src in ROOT.glob(pattern):
            dest = tmp / src.relative_to(ROOT)
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dest)
    if family == "scalar":
        source = ROOT / "examples/linked/main.sator"
        flags = ["--contract", "spec.sator"]
        verdict = "portable-scalar 1"
    elif family == "binary64":
        source = ROOT / "examples/checked64/tree.sator"
        flags = ["--binary64", "--contract", "spec.sator", "--result", "33153",
                 "--arg", "257", "--arg", "1.0000000000000002"]
        verdict = "portable-binary64 1"
    elif family == "universal":
        source = ROOT / "examples/extrema64/main.sator"
        flags = ["--binary64", "--all-inputs"]
        verdict = "portable-binary64-all-inputs 0"
    else:
        raise SystemExit("unknown family")
    shutil.copyfile(source, tmp / "input.sator")
    if "--contract" in flags:
        shutil.copyfile(source.with_name("spec.sator"), tmp / "spec.sator")

    empty = tmp / "path"
    empty.mkdir()
    env = dict(os.environ, PATH=str(empty), SATOR_LEAN=lean, SATOR_RUSTC=str(empty / "rustc"))
    output = tmp / "out"
    # Use an absolute script with its local verify.py available on sys.path.
    command = [sys.executable, tmp / "tools/compile_sator.py", "input.sator", "--from-source",
               "--all-targets", "-o", output, *flags]
    p = subprocess.run(command, env=env, cwd=tmp, text=True, capture_output=True, timeout=1200)
    if p.returncode or not p.stdout.startswith("TENET_ACCEPT " + verdict + "\n"):
        raise SystemExit(f"unexpected source build verdict {p}")
    print(p.stdout, end="", flush=True)
    files = {"app.wasm": None, "app.elf": "--elf", "app.ptx": "--ptx", "app.v": "--verilog"}
    if {f.name for f in output.iterdir()} != set(files) | {"portable.wasm"}:
        raise SystemExit("expected precisely the compiler and all four outputs")

    # Only now give the test access to a host Wasm engine.
    def run(*args):
        subprocess.run(args, cwd=tmp, check=True, timeout=300)

    compiler = output / "portable.wasm"
    host = ROOT / "tools/opera.mjs"
    run(sys.executable, ROOT / "tools/assemble_opera.py", "--portable", "-o", "portable.sator")
    run("node", host, compiler, "portable.sator", "-o", "again.wasm")
    if not compiler.stat().st_size or compiler.read_bytes() != (tmp / "again.wasm").read_bytes():
        raise SystemExit("published compiler is not self-reproducing")
    print("Node reproduced portable.wasm", compiler.stat().st_size, "bytes", flush=True)
    for name, flag in files.items():
        options = [] if family == "scalar" else ["--binary64"]
        if flag:
            options.append(flag)
        elif family == "scalar":
            options.append("--linked")
        run("node", host, compiler, "input.sator", "--portable", *options, "-o", name)
        file = output / name
        if not file.stat().st_size or file.read_bytes() != (tmp / name).read_bytes():
            raise SystemExit(f"Node disagrees with source build for {name}")
        print(f"{family} {name} {file.stat().st_size} bytes identical", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="opera-source-") as folder:
        main(Path(folder), sys.argv[1])
