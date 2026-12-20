"""Run self-hosted Windows x64 OPERA under Wine on Linux, using a trusted Linux build."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from assemble_opera import assemble
from check_native import LEVELS, ROOT, identical, opera_inputs, positive, run
from check_native_fp import bits


def check(tmp, compiler, wine):
    # Wine accepts relative filenames in its current drive. Keep sources
    # beneath the checkout and pass the same names to both compilers.
    def pe(exe, *args, fail=False):
        result = subprocess.run([wine, exe, *args], cwd=ROOT, stdout=subprocess.PIPE, timeout=180)
        if result.returncode != (2 if fail else 0):
            raise RuntimeError(f"Wine returned {result.returncode} for {exe} {args}")
        return result.stdout

    source = tmp / "código OPERA.sator"
    source.write_bytes(assemble(native=True))
    example = tmp / "entrada com espaço.sator"
    example.write_bytes((ROOT / "examples/soma.sator").read_bytes())
    references = {}
    for kind in ["macos-arm64", "linux-x64", "wasm", "swift", "c"]:
        path = tmp / kind
        run(compiler, "bootstrap", source, "--target", kind, "-o", path, isolated=True)
        references[kind] = path

    stages = []
    for level in LEVELS:
        work = tmp / level
        work.mkdir()
        first, second, third = [work / (s + ".exe") for s in ("one", "two", "three")]
        args = ["bootstrap", source, "--target", "windows-x64", level, "-o"]
        run(compiler, *args, first, isolated=True)
        pe(first, *args, second)
        pe(second, *args, third)
        identical(first, second)
        identical(second, third)
        stages.append(third)
        for kind, expected in references.items():
            path = work / kind
            pe(third, "bootstrap", source, "--target", kind, "-o", path)
            identical(path, expected)
        positive(pe(third, "run", example), 42)
        positive(pe(third, "run", "examples/recursive_sum.sator", "--entry", "total",
                    "--", "1", "101", "2"), 10100)
        app = work / "saída executável.exe"
        command = ["build", example, "--target", "windows-x64", level, "-o", app]
        pe(third, *command)
        positive(pe(app), 42)
        words = work / "words.exe"
        pe(third, "build", "tests/native/runtime.sator", "--entry", "records",
           "--target", "windows-x64", level, "-o", words)
        positive(pe(words, "6", "1"), 235645674)
        positive(pe(words, "4294967295", "0"), 0)
        pe(words, "4294967296", "0", fail=True)
        pe(words, "0", "2", fail=True)
        saved = app.read_bytes()
        pe(third, *command, fail=True)
        if saved != app.read_bytes():
            raise AssertionError("Windows build overwrote its output")
        fp = work / "tree.exe"
        pe(third, "build", "examples/checked64/tree.sator", "--target", "windows-x64",
           level, "-o", fp)
        positive(pe(fp, "257", str(bits(1.0000000000000002))), bits(33153.0))
        print(f"Wine {level} reproduced PE, Mach-O, ELF, Wasm, Swift and C", flush=True)

    for i, exe in enumerate(stages):
        for j, expected in enumerate(stages):
            path = tmp / f"cross-{i}-{j}.exe"
            pe(exe, "bootstrap", source, "--target", "windows-x64", LEVELS[j], "-o", path)
            identical(path, expected)
    # Recreate the package from individual files through Windows file I/O.
    exe = stages[1]
    assembler = tmp / "assemble.exe"
    pe(exe, "bootstrap", "opera/text.sator", "tools/assemble.sator",
       "--target", "windows-x64", "-o", assembler)

    packed, joined = tmp / "templates", tmp / "joined.sator"
    pe(assembler, "pack", "opera/modules", *opera_inputs("c/*.c", "swift/*.swift", "runtime/*", "*.v"),
       "-o", packed)
    pe(assembler, "join", "opera/modules", *opera_inputs("*.sator", "native/*.sator"), packed, "-o", joined)
    identical(source, joined)
    targets = tmp / "targets.sator"
    pe(assembler, "emit", "opera/modules", *opera_inputs("c/*.c", "swift/*.swift", "runtime/*", "*.v"),
       "-o", targets)
    pure = tmp / "pure.sator"
    pe(assembler, "self", targets, *opera_inputs("*.sator", "native/*.sator", "runtime/*.sator"), "-o", pure)
    identical(source, pure)
    seed = ["bootstrap", "opera/compiler.sator", "--target", "wasm", "-o"]
    run(compiler, *seed, tmp / "linux.wasm", isolated=True)
    pe(exe, *seed, tmp / "windows.wasm")
    identical(tmp / "linux.wasm", tmp / "windows.wasm")
    print("Wine passed all 16 level pairs, source assembly and seed reproduction", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("opera", type=Path, help="self-hosted Linux x86-64 executable")
    parser.add_argument("--wine", default="wine", help="Wine command or absolute path")
    args = parser.parse_args()
    compiler = args.opera.resolve(strict=True)
    os.chdir(ROOT)
    with tempfile.TemporaryDirectory(prefix="opera-wine-") as work:
        check(Path(os.path.relpath(work, ROOT)), compiler, args.wine)
