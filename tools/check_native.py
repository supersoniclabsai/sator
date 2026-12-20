"""Rebuild OPERA three times per level and compare with the Wasm stage."""
import argparse
import hashlib
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile

from assemble_opera import assemble
from check_native_objects import TARGETS, check_objects
from check_native_devices import check_devices
from check_native_fp import check_fp, soft_check

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples"
ARRAYS = ROOT / "tests/native/arrays.sator"
TESTS = ROOT / "tests/native"
LEVELS = ["-O0", "-O1", "-O2", "-O3"]


def run(*args, isolated=False, fail=False, trap=False, cwd=ROOT):
    env = dict(os.environ, PATH="") if isolated else None
    result = subprocess.run(args, cwd=cwd, env=env, capture_output=True, timeout=180)
    if trap:
        # Linux and Darwin report signals as negative return codes.
        # Windows surfaces the status of UD2 or integer division by zero.
        if result.returncode >= 0 and result.returncode not in (0xc000001d, 0xc0000094):
            raise RuntimeError(f"expected a trap for {args}, got {result.returncode}")
    elif (result.returncode != 0) != fail or result.returncode < 0:
        raise RuntimeError(f"{args} exited {result.returncode}\n{result.stderr.decode(errors='replace')[:2000]}")
    return result.stdout


def identical(a, b):
    if not a.stat().st_size or a.read_bytes() != b.read_bytes():
        raise AssertionError(f"different or empty artifacts {a} {b}")


def positive(output, expected):
    if output != (str(expected) + "\n").encode():
        raise AssertionError(f"expected {expected}, got {output!r}")


def opera_inputs(*patterns):
    return sorted(p.relative_to(ROOT).as_posix() for pattern in patterns
                  for p in (ROOT / "opera").glob(pattern) if p.is_file())


def examples(tmp, exe, target, level):
    def call(*args, **kw):
        return run(exe, *args, isolated=True, **kw)
    soma = EXAMPLES / "soma.sator"
    recursive = EXAMPLES / "recursive_sum.sator"
    call("check", soma)
    call("check", recursive)
    positive(call("run", soma), 42)
    positive(call("run", soma, "--entry", "soma_saturada", "--", "234", "4294967295"), 4294967295)
    positive(call("run", recursive), 2147778563)
    positive(call("run", recursive, "--entry", "total", "--", "1", "101", "2"), 10100)
    call("run", soma, "--entry", "soma_saturada", "--", "0", "4294967296", fail=True)
    call("run", soma, "--entry", "soma_nao_diminui", "--", "0", "1", fail=True)
    for entry, cases in {
        "main": [((n, b), sum(7 + i*b + i*(i-1)//2 for i in range(n)) % (1 << 32))
                 for n, b in [(0, 1), (7, 9), (55, 4294967293)]],
        "lazy": [((0,), 17), ((5,), 33)],
        "index": [((1,), 42)],
        "divide": [((2,), 42)],
        "powers": [((x, y), ((x//8 ^ x%16 ^ y*64) + (x >> 17) + (x << 8)) % (1 << 32))
                   for x, y in [(0, 1), (12345, 7654321), (4294967295, 4294967295)]],
    }.items():
        binary = tmp / (entry + ".exe")
        call("build", ARRAYS, "--entry", entry, "--target", target, level, "-o", binary)
        for args, expected in cases:
            words = list(map(str, args))
            positive(call("run", ARRAYS, "--entry", entry, level, "--", *words), expected)
            positive(run(binary, *words, isolated=True), expected)
        if entry in ("divide", "index"):
            bad = "0" if entry == "divide" else "2"
            call("run", ARRAYS, "--entry", entry, "--", bad, fail=True)
            run(binary, bad, isolated=True, trap=True, cwd=tmp)
    first, second = tmp / "ação 1.sator", tmp / "two.sator"
    first.write_text("def twice(x : U32) : U32\n  x + x\nend")
    second.write_text("def main() : U32\n  twice(21)\nend\n")
    call("check", first)
    positive(call("run", first, second), 42)
    app = tmp / "multiple.exe"
    call("build", first, second, "--target", target, "-o", app)
    positive(run(app, isolated=True), 42)
    saved = app.read_bytes()
    call("build", soma, "--target", target, "-o", app, fail=True)
    if app.read_bytes() != saved:
        raise AssertionError("clobbered existing file")
    for text in ("law bad()\n  0\nend\n", "law q()\n  true\nend\ndef main() : Bool\n  q()\nend\n",
                 "kernel def main(): U32\n  return false\nend\n"):
        second.write_text(text)
        call("check", second, fail=True)
    call("build", soma, "--verified", "--target", target, "-o", tmp/"verified", fail=True)
    if (tmp / "verified").exists():
        raise AssertionError("unexpected verified output")


def files(tmp, exe, target, level, compiler=None):
    def app(entry):
        binary = tmp / ("files-" + entry + "-" + target + ".exe")
        output = binary.with_suffix("." + target) if compiler else binary
        run(exe, "build", TESTS/"files.sator", "--entry", entry, "--target", target,
            level, "-o", output, isolated=True)
        if compiler:
            run(*compiler, output, "-o", binary)
        return binary

    first, last = tmp/"bytes ã", tmp/"empty"
    first.write_bytes(bytes(range(256))*128 + b"\n")
    last.write_bytes(b"")
    path = tmp/("payload-" + target)
    join = app("join")
    data = first.read_bytes()
    if run(join, "--bytes", first, "0", last, "1", isolated=True) != data[::-1]:
        raise AssertionError("binary input reversed incorrectly")
    if run(join, "--raw", last, "1", first, "0", isolated=True) != b"".join(
            (v + 1).to_bytes(4, "little") for v in data):
        raise AssertionError("word output has wrong values or byte order")
    if run(join, "--raw", last, "1", last, "0", isolated=True):
        raise AssertionError("empty raw output is nonempty")
    for arguments in [(last, "0", last, "0"), (first, "1", last, "1"),
                      (first, "0", first, "2"), (first, "4294967296", last, "0")]:
        run(join, "--bytes", "-o", path, *arguments, isolated=True, fail=True)
        if path.exists():
            raise AssertionError("invalid bytes published")
    run(join, "--bytes", "-o", path, first, "0", first, "1", isolated=True)
    run(join, "--bytes", "-o", path, first, "0", last, "0", isolated=True, fail=True)
    if path.read_bytes() != data[::-1] + data:
        raise AssertionError("clobbered binary file")
    if compiler is None:
        positive(run(app("length"), first, isolated=True), len(data))
        positive(run(app("empty"), last, isolated=True), 1)
        if run(app("repeated"), "--raw", "2", "4294967295", isolated=True) != b"\xff"*8:
            raise AssertionError("array returned by a scalar entry")


def seed_host(tmp, source, seed, apple):
    module = tmp / "opera.wasm"
    if apple:
        swift = tmp / "apple"
        cache = os.environ.get("SWIFT_MODULECACHE_PATH", str(tmp/"modules"))
        run("swiftc", "-warnings-as-errors", "-O", "-module-cache-path", cache,
            ROOT/"tools/apple.swift", ROOT/"opera/swift/Files.swift", "-o", swift)
        # Relink from the small Wasm kernel without Node, Lean or Cargo.
        large = tmp / "large.wasm"
        run(swift, seed, "compile", "compile_large", ROOT/"opera/compiler.sator", "-o", large, isolated=True)
        run(swift, large, "compile_large", "compile", source, "-o", module, isolated=True)
        return [swift, module, "--native"], module
    run("node", ROOT/"tools/native.mjs", "--seed", seed, source, "-o", module)
    return ["node", ROOT/"tools/native.mjs", module], module


def rebuild_checkout(tmp, seed, exe, source, target, files):
    # One checkout contains a Wasm file host. The second starts with only
    # the dialect sources, their runtime text and an existing OPERA binary.
    apple = target == "macos-arm64"
    cold, warm = tmp / "seed build", tmp / "native build"
    cold_tools = (["tools/apple.swift", "tools/build_apple.sh"] if apple
                  else ["tools/opera.mjs", "tools/native.mjs"])
    tools = ["tools/rebuild_native.sh", "tools/assemble.sator", "examples/soma.sator"]
    for folder, extra in [(cold, cold_tools), (warm, [])]:
        for name in files + tools + extra:
            path = folder / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, path)
    recipe = ["tools/build_apple.sh"] if apple else ["tools/rebuild_native.sh", "--seed"]
    run("bash", *recipe, seed, "products", cwd=cold)
    # Restrict the recipe itself to essential shell tools. Compiler and
    # source assembly invocations run with an entirely empty PATH.
    bin_dir = warm / "bin"
    bin_dir.mkdir()
    utility = ["codesign", "shasum"] if apple else ["sha256sum"]
    for tool in ["uname", "mkdir", "dirname", "mktemp", "cmp", "rm"] + utility:
        path = shutil.which(tool)
        if not path:
            raise RuntimeError(f"missing shell utility {tool}")
        (bin_dir / tool).symlink_to(Path(path).absolute())
    shutil.copy2(exe, warm / "opera-in")
    env = {"PATH": str(bin_dir), "LC_ALL": "C"}
    subprocess.run([shutil.which("bash"), "tools/rebuild_native.sh", "./opera-in", "products"],
                   cwd=warm, env=env, check=True, timeout=240)
    baseline = cold / "products"
    actual = warm / "products"
    identical(source, actual / "opera.sator")
    identical(exe, actual / "opera")
    identical(seed, actual / "seed.wasm")
    if sorted(p.name for p in baseline.iterdir()) != sorted(p.name for p in actual.iterdir()):
        raise AssertionError("different product lists")
    for path in baseline.iterdir():
        identical(path, actual / path.name)
    print("Isolated builds from the seed and the native executable matched", flush=True)


def assembly_checks(tmp, exe, seed, source, target, apple):
    # Exercise the assembler through both ABIs. Reverse the lists so file
    # order cannot accidentally substitute for the manifest and filename sort.
    parts = ["opera/text.sator", "tools/assemble.sator"]
    combined = tmp / "assemble.sator"
    combined.write_bytes(b"\n".join((ROOT / f).read_bytes() for f in parts))
    native = tmp / "assemble.exe"
    wasm, rebuilt = tmp / "assemble.wasm", tmp / "rebuilt.wasm"
    run(exe, "bootstrap", *parts, "--target", target, "-o", native, isolated=True)
    run(exe, "bootstrap", *parts, "--target", "wasm", "-o", rebuilt, isolated=True)
    if apple:
        run(tmp/"apple", seed, "compile", "compile", combined, "-o", wasm, isolated=True)
        host = [tmp/"apple", wasm, "--native"]
    else:
        run("node", ROOT/"tools/opera.mjs", seed, combined, "-o", wasm)
        host = ["node", ROOT/"tools/native.mjs", wasm]
    identical(wasm, rebuilt)
    recovered = tmp / "seed-from-native.wasm"
    run(exe, "bootstrap", "opera/compiler.sator", "--target", "wasm", "-o", recovered, isolated=True)
    identical(seed, recovered)

    manifest = "opera/modules"
    texts = opera_inputs("c/*.c", "swift/*.swift", "runtime/*", "*.v")[::-1]
    common, drivers = opera_inputs("*.sator")[::-1], opera_inputs("native/*.sator")[::-1]
    packed = tmp / "packed-native"
    for name, launcher in [("native", [native]), ("wasm", host)]:
        templates = tmp / f"packed-{name}"
        joined = tmp / f"joined-{name}.sator"
        run(*launcher, "pack", manifest, *texts, "-o", templates, isolated=name == "native" or apple)
        run(*launcher, "join", manifest, *common, *drivers, templates, "-o", joined,
            isolated=name == "native" or apple)
        identical(source, joined)
        if name == "wasm":
            identical(packed, templates)
    for mode in ("core", "full"):
        dest = tmp / (mode + ".sator")
        run(native, mode, manifest, *common, "-o", dest, isolated=True)
        if dest.read_bytes() != assemble(portable=mode == "full"):
            raise AssertionError(f"different {mode} assembly")

    def reject(*args, cwd=ROOT):
        path = tmp / "forbidden.sator"
        run(native, *args, "-o", path, fail=True, isolated=True, cwd=cwd)
        if path.exists():
            raise AssertionError(f"unexpected output for {args}")

    reject("pack", manifest, *(p for p in texts if p != "opera/c/files.c"))
    reject("pack", manifest, *texts, texts[0])
    reject("join", manifest, *common, packed)
    reject("full", manifest, *(p for p in common if p != "opera/wasm.sator"))
    reject("core", manifest, *(["opera/compiler.sator"] * 64))
    repo = tmp / "fixture"
    op = repo / "opera"
    op.mkdir(parents=True)
    (op / "modules").write_bytes(b" # comment\ncore\tdemo a=b b=c compile=run # renamed")
    (op / "driver.sator").write_bytes(b"driver")
    api = ["core", manifest, "opera/driver.sator", "opera/demo.sator"]
    demo = op / "demo.sator"
    demo.write_bytes(b"kernel def compile()\na() b() a b\nend")
    result = tmp / "renamed"
    run(native, *api, "-o", result, isolated=True, cwd=repo)
    if result.read_bytes() != b"kernel def run()\nc() c() a b\nend\ndriver":
        raise AssertionError("incorrect sequential renaming")
    for invalid in (b"compile()", b"kernel def compile()\ncompile()", b"missing()"):
        demo.write_bytes(invalid)
        reject(*api, cwd=repo)
    for bad in (b"unknown demo", b"core demo a", b"core demo a==b", b"core demo a="):
        (op / "modules").write_bytes(bad)
        reject(*api, cwd=repo)
    (op / "modules").write_bytes(b"template chunk demo.sator")
    demo.write_bytes(b"contains\0nul")
    reject("pack", manifest, "opera/demo.sator", cwd=repo)
    print("SATOR assembled all profiles and reproduced the seed and native source", flush=True)
    if target != "windows-x64":
        rebuild_checkout(tmp, seed, exe, source, target, [manifest, *texts, *common, *drivers])


def source_checks(tmp, exe, source, target, apple):
    # Run a third, independent host for the whole file protocol. Check the
    # source and the image it generates without an assembler in PATH.
    cc = os.environ.get("CC", "gcc" if target == "windows-x64" else "cc")
    compiler = [cc, "-std=c11", "-pedantic", "-Wall", "-Wextra", "-Werror"]
    c, second = tmp/"compiler.c", tmp/"second.c"
    host, rebuilt = tmp/"c-host.exe", tmp/"from-c.exe"
    run(exe, "bootstrap", source, "--target", "c", "-O3", "-o", c, isolated=True)
    run(*compiler, c, "-o", host)
    run(host, "bootstrap", source, "--target", "c", "-O3", "-o", second, isolated=True)
    identical(c, second)
    run(host, "bootstrap", source, "--target", target, "-O3", "-o", rebuilt, isolated=True)
    identical(exe, rebuilt)
    for name, args, expected in [("lazy", ["0"], 17), ("index", ["1"], 42), ("powers", ["8", "1"], 2121)]:
        path = tmp / (name + ".c")
        binary = tmp / ("c-" + name + ".exe")
        run(exe, "c", ARRAYS, "--entry", name, "-o", path, isolated=True)
        run(*compiler, "-O2", path, "-o", binary)
        positive(run(binary, *args, isolated=True), expected)
    files(tmp, exe, "c", "-O3", compiler)
    caller = tmp/"library.o"
    run(*compiler, "-c", TESTS/"library.c", "-o", caller)
    for lang in ["c", "swift"] if apple else ["c"]:
        generated = tmp / ("library." + lang)
        linked = tmp / ("app-" + lang + ".exe")
        run(exe, "lib", TESTS/"abi.sator", "--target", lang, "--entry", "mix",
            "-O3", "-o", generated, isolated=True)
        if lang == "swift":
            cache = os.environ.get("SWIFT_MODULECACHE_PATH", str(tmp/"modules"))
            run("swiftc", "-warnings-as-errors", "-parse-as-library", "-module-cache-path", cache,
                "-O", generated, caller, "-o", linked)
        else:
            run(*compiler, "-O2", generated, caller, "-o", linked)
        run(linked)
    print("C compiler reproduction, examples and C ABI libraries passed", flush=True)


def swift_check(tmp, exe, source, native):
    cache = os.environ.get("SWIFT_MODULECACHE_PATH", str(tmp/"modules"))
    files(tmp, exe, "swift", "-O3", ["swiftc", "-warnings-as-errors", "-module-cache-path", cache])
    generated = tmp / "compiler.swift"
    run(exe, "bootstrap", source, "--target", "swift", "-O3", "-o", generated, isolated=True)
    swift = tmp / "swift"
    run("swiftc", "-warnings-as-errors", "-module-cache-path", cache, generated, "-o", swift)
    rebuilt, image = tmp/"rebuilt.swift", tmp/"swift-native"
    run(swift, "bootstrap", source, "--target", "swift", "-O3", "-o", rebuilt, isolated=True)
    identical(generated, rebuilt)
    run(swift, "bootstrap", source, "--target", "macos-arm64", "-O3", "-o", image, isolated=True)
    identical(native, image)
    for filename, entry, args, expected in [
        (EXAMPLES/"soma.sator", "main", [], 42),
        (EXAMPLES/"recursive_sum.sator", "total", ["1", "101", "2"], 10100),
        (ARRAYS, "lazy", ["0"], 17),
    ]:
        path = tmp / f"{entry}.swift"
        program = tmp / f"swift-{entry}"
        run(exe, "build", filename, "--entry", entry, "--target", "swift", "-o", path, isolated=True)
        run("swiftc", "-warnings-as-errors", "-O", "-module-cache-path", cache, path, "-o", program)
        positive(run(program, *args, isolated=True), expected)
    print("Swift compiler reproduction and standalone examples passed", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--seed", type=Path, help="trusted small compiler.wasm")
    cli.add_argument("--opera", type=Path, help="Cargo stage zero")
    cli.add_argument("--cases", type=int, default=28, help="random objects per level, -1 skips differential tests")
    opts = cli.parse_args()
    target = TARGETS.get((platform.system(), platform.machine().lower()))
    if not target:
        cli.error("requires macOS arm64, Linux x86-64 or Windows x64")
    apple = target == "macos-arm64"
    if not opts.seed and not opts.opera:
        cli.error("provide --seed or --opera")
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        source = tmp / "opera.sator"
        source.write_bytes(assemble(native=True))
        seed = opts.seed.resolve() if opts.seed else tmp / "small.wasm"
        if not opts.seed:
            run(opts.opera.resolve(), "bootstrap", "-o", seed)
        host, module = seed_host(tmp, source, seed, apple)
        if opts.opera:
            for kind, flags, expected in [("source", ["--source"], source), ("wasm", ["--target", "wasm"], module)]:
                actual = tmp / ("cargo-" + kind)
                run(opts.opera.resolve(), "bootstrap", *flags, "-o", actual)
                identical(actual, expected)
        stages = []
        for level in LEVELS:
            work = tmp / level
            work.mkdir()
            one, two, three = [work / (x + ".exe") for x in ("one", "two", "three")]
            args = ["bootstrap", source, "--target", target]
            run(*host, *args, level, "-o", one)
            if apple:
                run("codesign", "--verify", "--strict", one)
            run(one, *args, level, "-o", two, isolated=True)
            run(two, *args, level, "-o", three, isolated=True)
            identical(one, two)
            identical(two, three)
            if opts.opera:
                run(opts.opera.resolve(), "bootstrap", "--target", target, level, "-o", work/"cargo")
                identical(one, work/"cargo")
            run(three, "bootstrap", source, "--target", "wasm", "-o", work/"rebuilt", isolated=True)
            identical(module, work/"rebuilt")
            examples(work, three, target, level)
            files(work, three, target, level)
            stages.append(three)
            print(target, level, one.stat().st_size, hashlib.sha256(one.read_bytes()).hexdigest(), flush=True)
        for i, compiler in enumerate(stages):
            for j, generated in enumerate(stages):
                path = tmp / f"cross-{i}-{j}"
                flags = ["--no-opt"] if j == 0 else [] if j == 1 else ["-O0", LEVELS[j]]
                run(compiler, *args, *flags, "-o", path, isolated=True)
                identical(generated, path)
        print("Three stages, Wasm round-trip, CLI and all 16 level pairs passed", flush=True)
        assembly_checks(tmp, stages[1], seed, source, target, apple)
        check_objects(stages[3], tmp, target, opts.cases)
        check_devices(stages[3], tmp)
        soft_check(stages[3], tmp, source, target)
        check_fp(stages[3], tmp, ["run", target, "c"] + (["swift"] if apple else []))
        source_checks(tmp, stages[3], source, target, apple)
        if apple:
            swift_check(tmp, stages[3], source, stages[3])


if __name__ == "__main__":
    main()
