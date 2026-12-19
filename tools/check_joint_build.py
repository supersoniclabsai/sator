"""Compare checked OPERA publication without Node on PATH against independent Node invocations."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from verify import ROOT


def main(tmp, tenet, family):
    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    if not lean:
        raise SystemExit("expected Lean")
    host = ROOT / "tools/opera.mjs"
    compiler = tmp / "portable.wasm"
    output = tmp / "published"
    empty = tmp / "path"
    empty.mkdir()
    env = dict(os.environ, PATH=str(empty), SATOR_LEAN=lean, SATOR_RUSTC=str(empty / "rustc"))

    def run(*args):
        subprocess.run(args, cwd=tmp, check=True, timeout=300)

    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    run(sys.executable, ROOT / "tools/assemble_opera.py", "--portable", "-o", "portable.sator")
    run("node", host, "seed.wasm", "portable.sator", "-o", compiler)

    if family == "scalar":
        src = ROOT / "examples/linked/main.sator"
        options = ["--contract", src.with_name("spec.sator")]
        verdict = "portable-scalar 1"
    elif family == "binary64":
        src = ROOT / "examples/checked64/tree.sator"
        options = ["--contract", src.with_name("spec.sator"), "--binary64", "--result",
                   "33153", "--arg", "257", "--arg", "1.0000000000000002"]
        verdict = "portable-binary64 1"
    elif family == "universal":
        src = ROOT / "examples/extrema64/main.sator"
        options = ["--binary64", "--all-inputs"]
        verdict = "portable-binary64-all-inputs 0"
    else:
        raise SystemExit("unknown portable family")

    def compile_set(flags, seed=compiler, reject=None):
        cmd = [sys.executable, ROOT / "tools/compile_sator.py", src, "--unified-wasm", seed,
               "--all-targets", *flags, "-o", output]
        p = subprocess.run(cmd, cwd=tmp, env=env, capture_output=True, text=True, timeout=1200)
        if reject is None:
            if p.returncode or not p.stdout.startswith("TENET_ACCEPT " + verdict + "\n"):
                raise SystemExit(f"missing checked publication {p}")
            print(p.stdout, end="", flush=True)
        else:
            if not p.returncode or reject not in p.stderr or "TENET_ACCEPT" in p.stdout:
                raise SystemExit(f"unexpected publication {p}")
            print("synthetic rejection", reject, p.returncode, flush=True)

    if family == "scalar":
        false = tmp / "false.sator"
        false.write_text("law impossible(x: U4, y: U4, flag: Bool)\n  main(x, y, flag) != main(x, y, flag)\nend\n")
        compile_set(["--contract", false], reject="kernel replay failed")
    elif family == "binary64":
        compile_set(["33154" if x == "33153" else x for x in options], reject="invalid binary64 invocation")
    else:
        compile_set(options, seed="seed.wasm", reject="portable OPERA rejected")
    if output.exists() or output.is_symlink():
        raise SystemExit("a rejected compilation created output")

    compile_set(options)
    expected = {"app.wasm": None, "app.elf": "--elf", "app.ptx": "--ptx", "app.v": "--verilog"}
    if {f.name for f in output.iterdir()} != set(expected):
        raise SystemExit("missing or extra published file")
    compile_set(options, reject="output already exists")
    for name, flag in expected.items():
        flags = ["--binary64"] if family != "scalar" else []
        if flag:
            flags.append(flag)
        elif family == "scalar":
            flags.append("--linked")
        other = tmp / name
        run("node", host, compiler, src, "--portable", *flags, "-o", other)
        item = output / name
        if item.is_symlink() or not item.stat().st_size or item.read_bytes() != other.read_bytes():
            raise SystemExit(f"mismatched {item}")
        if os.name == "posix" and os.access(item, os.X_OK) != (name == "app.elf"):
            raise SystemExit(f"incorrect execution mode for {item}")
        print(f"{family} {name} {item.stat().st_size} bytes identical", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="portable-output-") as folder:
        main(Path(folder), Path(sys.argv[1]).resolve(strict=True), sys.argv[2])
