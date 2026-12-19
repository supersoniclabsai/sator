"""Compile without access to the SATOR writers and review the exact outputs."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from verify import ROOT, hardware


def main(tmp, tenet, family):
    lean = shutil.which(os.environ.get("SATOR_LEAN", "lean"))
    if not lean:
        raise SystemExit("expected Lean")
    empty = tmp / "no-tools"
    empty.mkdir()
    env = dict(os.environ, PATH=str(empty), SATOR_LEAN=lean, SATOR_RUSTC=str(empty / "rustc"))
    tools = ROOT / "tools"
    isolated = tmp / "standalone/tools"
    isolated.mkdir(parents=True)
    host = isolated / "opera.mjs"
    shutil.copyfile(tools / "opera.mjs", host)

    def run(*args, clean=False):
        subprocess.run(args, cwd=tmp, check=True, env=env if clean else None, timeout=1200)

    def compare(a, b):
        data = (tmp / a).read_bytes()
        if not data or data != (tmp / b).read_bytes():
            raise SystemExit(f"{a} and {b} differ")
        print(a, b, len(data), "bytes identical", flush=True)

    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    run(sys.executable, tools / "assemble_opera.py", "--portable", "-o", "full.sator", clean=True)
    run("node", host, "seed.wasm", "full.sator", "-o", "full.wasm")
    portable = ["node", host, "full.wasm"]
    if family == "bootstrap":
        run(sys.executable, tools / "seed.py", "full.sator", "-o", "lean.wasm", clean=True)
        compare("full.wasm", "lean.wasm")
        run(*portable, "full.sator", "-o", "again.wasm")
        compare("full.wasm", "again.wasm")
        src = ROOT / "examples/scan.sator"
        run(*portable, src, "--entry", "main", "-o", "scan.wasm")
        run(tenet, "verify", src, "--kernel", "--wasm", "scan.wasm", "--unified-wasm", "lean.wasm", clean=True)
        for i, entry in enumerate(["elf:", "unknown:main", "rtl64:main", "ptx:main"]):
            out = tmp / f"rejected-{i}"
            proc = subprocess.run([*portable, src, "--entry", entry, "-o", out],
                                  cwd=tmp, capture_output=True, text=True, timeout=60)
            if not proc.returncode or "SATOR rejected input" not in proc.stderr or out.exists():
                raise SystemExit(f"unexpected portable rejection {proc}")
            print("synthetic", entry, proc.returncode, proc.stderr.strip(), flush=True)
        return
    if family not in ("scalar", "binary64"):
        raise SystemExit("expected scalar, binary64 or bootstrap")
    fp = family == "binary64"
    src = ROOT / ("examples/checked64/tree.sator" if fp else "examples/linked/main.sator")
    selector = ["--binary64"] if fp else ["--linked"]
    run(*portable, src, "--portable", *selector, "-o", "app.wasm")
    reference = ["node", tools / "opera.mjs", "seed.wasm", src]
    run(*reference, *selector, "-o", "expected.wasm")
    compare("app.wasm", "expected.wasm")
    for target in ("elf", "ptx", "verilog"):
        flags = (["--binary64"] if fp else []) + ["--" + target]
        if fp and target == "verilog":
            run(*portable, src, "--entry", "rtl64:main", "-o", "wrapper.v")
            (tmp / target).write_bytes((tmp / "wrapper.v").read_bytes() + hardware())
        else:
            run(*portable, src, "--portable", *flags, "-o", target)
        run(*reference, *flags, "-o", "expected." + target)
        compare(target, "expected." + target)
        cmd = [sys.executable, tools / "verify.py"] if target == "ptx" else [tenet, "verify"]
        cmd += [src, "--contract", src.with_name("spec.sator"), "--unified-wasm", "full.wasm",
                "--wasm", "app.wasm", *flags, target]
        if fp:
            cmd += ["--result", "33153"]
            cmd += ["--arg", "257", "--arg"] if target == "ptx" else ["--", "257"]
            cmd.append("1.0000000000000002")
        run(*cmd, clean=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="opera-portable-") as folder:
        main(Path(folder), Path(sys.argv[1]).resolve(strict=True), sys.argv[2])
