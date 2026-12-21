"""Bootstrap OPERA and test a SATOR release archive on its target host."""
import argparse
import gzip
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tarfile
import tempfile
import zipfile

from assemble_opera import assemble

ROOT = Path(__file__).resolve().parents[1]
RELEASE = ROOT / "target/release"
DIST = ROOT / "target/dist"
COMMANDS = ("sator", "opera", "tenet", "arepo")
HOSTS = {
    ("Linux", "x86_64"): "linux-x64",
    ("Windows", "amd64"): "windows-x64",
    ("Darwin", "arm64"): "macos-arm64",
    ("Darwin", "x86_64"): "macos-x64",
}
EXE = ".exe" if os.name == "nt" else ""
SOMA = "examples/soma.sator"


def run(*args, cwd=ROOT, isolated=False, expect=None):
    env = dict(os.environ, PATH="") if isolated else None
    output = subprocess.check_output(args, cwd=cwd, env=env, timeout=240, encoding="utf-8")
    if expect is not None and output.strip() != expect:
        raise RuntimeError(f"{args}: expected {expect!r}, got {output!r}")


def compare(first, second):
    if not first.stat().st_size or first.read_bytes() != second.read_bytes():
        raise RuntimeError(f"bootstrap mismatch between {first} and {second}")


def native(work, target, files):
    for command in COMMANDS:
        files[f"bin/{command}{EXE}"] = RELEASE / (command + EXE)
    files["lean-toolchain"] = ROOT / "lean-toolchain"
    # Intel Macs use the compiler's C11 writer. Compare its source before
    # linking, since the system linker may embed build-specific metadata.
    backend = "c" if target == "macos-x64" else target
    compiler = RELEASE / ("opera" + EXE)
    previous = None
    for stage in (1, 2, 3):
        binary = work / f"opera-{stage}{EXE}"
        product = binary.with_suffix(".c") if backend == "c" else binary
        inputs = [] if previous is None else [files["opera.sator"]]
        run(compiler, "bootstrap", *inputs, "--target", backend, "-o", product, isolated=True)
        if previous is not None:
            compare(previous, product)
        previous = product
        if backend == "c":
            # Once stage two reproduces its own C, ship that tested executable.
            if stage == 3:
                break
            run("clang", "-std=c11", "-O0" if stage == 1 else "-O2", product, "-o", binary)
        compiler = binary
    files[f"bin/opera-native{EXE}"] = compiler


def portable(work, files):
    # The existing seed rebuild also checks the assembler, SATOR-only
    # sources, three native generations and the cross-target writers.
    kit = work / "bootstrap"
    run("bash", "tools/rebuild_native.sh", "--seed", files["seed.wasm"], kit)
    compare(files["opera.sator"], kit / "opera.sator")
    for name in ("opera.wasm", "targets.sator", "opera.c", "opera.swift"):
        files[name] = kit / name
    for name in ("tools/assemble.sator", "tools/native.mjs", "tools/opera.mjs"):
        files[name] = ROOT / name
    for path in (ROOT / "opera").rglob("*.sator"):
        files[path.relative_to(ROOT).as_posix()] = path


def archive(path, folder, files):
    # Normalize timestamps and ownership so repacking the same inputs gives
    # the same bytes. Keep executable bits inside the Unix archives.
    if path.suffix == ".zip":
        with zipfile.ZipFile(path, "w") as out:
            for name, source in sorted(files.items()):
                info = zipfile.ZipInfo(f"{folder}/{name}")
                out.writestr(info, source.read_bytes(), zipfile.ZIP_DEFLATED, compresslevel=3)
    else:
        with gzip.GzipFile(path, "wb", compresslevel=3, mtime=0) as stream:
            with tarfile.open(fileobj=stream, mode="w") as out:
                for name, source in sorted(files.items()):
                    info = tarfile.TarInfo(f"{folder}/{name}")
                    info.mode = 0o755 if name.startswith("bin/") else 0o644
                    info.size = source.stat().st_size
                    with source.open("rb") as data:
                        out.addfile(info, data)


def check(folder, target, version):
    if target == "wasm":
        node = ["node", "tools/native.mjs"]
        run(*node, "--seed", "seed.wasm", "opera.sator", "-o", "rebuilt.wasm", cwd=folder)
        compare(folder / "opera.wasm", folder / "rebuilt.wasm")
        run(*node, "opera.wasm", "run", SOMA, cwd=folder, expect="42")
        return
    tools = {name: folder / "bin" / (name + EXE) for name in COMMANDS}
    for name, tool in tools.items():
        run(tool, "--version", cwd=folder, expect=f"{name} {version}")
    compiler = folder / "bin" / ("opera-native" + EXE)
    if target == "macos-arm64":
        run("codesign", "--verify", "--strict", compiler)
    run(compiler, "bootstrap", "opera/compiler.sator", "--target", "wasm", "-o",
        "rebuilt.wasm", cwd=folder, isolated=True)
    compare(folder / "seed.wasm", folder / "rebuilt.wasm")
    run(compiler, "run", SOMA, cwd=folder, isolated=True, expect="42")
    run(tools["arepo"], "check", SOMA, cwd=folder)
    run(tools["tenet"], "lean", SOMA, cwd=folder)
    run(tools["sator"], "run", SOMA, cwd=folder, expect="42")
    program = folder / ("soma" + EXE)
    run(tools["opera"], "build", SOMA, "-o", program, cwd=folder)
    run(program, cwd=folder, expect="42")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=[*HOSTS.values(), "wasm"])
    parser.add_argument("version")
    args = parser.parse_args()
    host = HOSTS.get((platform.system(), platform.machine().lower()))
    if args.target not in (host, "wasm"):
        parser.error(f"cannot test {args.target} on {host}")
    name = f"sator-v{args.version}-{args.target}"
    suffix = ".zip" if args.target in ("windows-x64", "wasm") else ".tar.gz"
    DIST.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=DIST) as tmp:
        work = Path(tmp)
        files = {
            "LICENSE": ROOT / "LICENSE",
            "README.md": ROOT / "RELEASE.md",
            SOMA: ROOT / SOMA,
            "opera/compiler.sator": ROOT / "opera/compiler.sator",
            "opera.sator": work / "opera.sator",
            "seed.wasm": work / "seed.wasm",
        }
        opera = RELEASE / ("opera" + EXE)
        run(opera, "bootstrap", "--source", "-o", files["opera.sator"])
        if files["opera.sator"].read_bytes() != assemble(native=True):
            raise RuntimeError("bundled compiler differs from the checked-out OPERA sources")
        run(opera, "bootstrap", "-o", files["seed.wasm"])
        if args.target == "wasm":
            portable(work, files)
        else:
            native(work, args.target, files)
        output = work / (name + suffix)
        archive(output, name, files)
        shutil.unpack_archive(output, work)
        check(work / name, args.target, args.version)
        output.replace(DIST / output.name)
        print(f"Tested {output.name} ({args.target})")


if __name__ == "__main__":
    main()
