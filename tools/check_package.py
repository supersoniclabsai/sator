"""Exercise the actual OPERA archive away from its source checkout."""
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile

from verify import ROOT


def check(tmp, opera):
    archive = tmp / "OPERA.zip"
    app = tmp / "OPERA"
    host = ROOT / "tools/opera.mjs"
    seed = tmp / "seed.wasm"

    def run(*args, cwd=tmp):
        subprocess.run(args, cwd=cwd, check=True, timeout=900)

    run(sys.executable, ROOT / "tools/package_opera.py", "-o", archive)
    with ZipFile(archive) as package:
        for item in package.namelist():
            if not item.startswith("OPERA/") or ".." in Path(item).parts:
                raise SystemExit(f"unexpected package path {item}")
        package.extractall(tmp)
    for name in ("LICENSE", "README.md", "examples/linked/spec.sator", "examples/checked64/spec.sator"):
        if not (app / name).read_bytes():
            raise SystemExit(f"missing package resource {name}")
    run(opera, "bootstrap", "-o", seed)
    portable = ["node", "tools/opera.mjs", "portable.wasm"]

    def compare(actual, expected):
        data = (app / actual).read_bytes()
        if not data or data != expected.read_bytes():
            raise SystemExit(f"package produced different bytes for {actual}")
        print(actual, len(data), "bytes matched", flush=True)

    run(*portable, "portable.sator", "-o", "next.wasm", cwd=app)
    compare("next.wasm", app / "portable.wasm")
    run("node", host, seed, app / "portable.sator", "-o", "reference.wasm")
    compare("portable.wasm", tmp / "reference.wasm")

    def example(source, output, *flags):
        source = Path("examples") / source
        mode = [] if source.name == "scan.sator" else ["--portable"]
        run(*portable, source, *mode, *flags, "-o", output, cwd=app)
        run("node", host, seed, ROOT / source, *flags, "-o", output)
        compare(output, tmp / output)

    example("scan.sator", "scan.wasm", "--entry", "main")
    example("arithmetic64/main.sator", "sum.wasm", "--binary64")
    example("linked/main.sator", "main.wasm", "--linked")
    example("checked64/tree.sator", "tree.wasm", "--binary64")
    for target in ("elf", "ptx", "verilog"):
        example("linked/main.sator", "main." + target, "--" + target)
        example("checked64/tree.sator", "tree." + target, "--binary64", "--" + target)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="opera-archive-") as folder:
        check(Path(folder), Path(sys.argv[1]).resolve(strict=True))
