"""Exercise immutable F64 locals with real OPERA outputs and synthetic substitutions."""
import argparse
from itertools import product
import json
from math import sqrt
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tempfile

from check_all_inputs import NODE
from check_elf64 import RUN
from check_rtl64 import simulate
from check_soft64 import INF, NAN, SIGN, bits, double
from verify import ROOT, verifier


def execute(tmp, images, container):
    web, elf, _, rtl = images
    values = [0, SIGN, 1, SIGN+1, (1<<52)-1, 1<<52, bits(1.25), bits(-3.5),
              bits(1.), bits(1.)+1, INF-1, INF, SIGN|INF, INF+1, NAN, NAN+42]
    rows = []
    for x, y in product(values, repeat=2):
        d = double(x) - double(y)
        rows.append(([x, y], bits(sqrt(abs((d+d)*d)))))
    data = b"".join(struct.pack("<QQ", *args) for args, _ in rows)
    got = subprocess.check_output(["node", "-e", NODE, web, "main"], input=data, timeout=30)
    if got != b"".join(struct.pack("<Q", v) for _, v in rows):
        raise SystemExit("synthetic Wasm bits disagree with host arithmetic")
    print("synthetic Wasm", len(rows), "passed", flush=True)
    simulate(tmp, rtl, rows)
    elf.chmod(0o700)
    (tmp / "cases.json").write_text(json.dumps([[elf.name, args, v] for args, v in rows]))
    if container:
        cmd = ["docker", "run", "--rm", "--pull", "never", "--network", "none",
               "-v", f"{tmp}:/work:ro", "-w", "/work", container, "python3", "-c", RUN]
    elif sys.platform == "linux" and platform.machine() == "x86_64":
        cmd = [sys.executable, "-c", RUN]
    else:
        raise SystemExit("use --linux-container with an x86-64 capable Linux host")
    subprocess.run(cmd, cwd=tmp, check=True, timeout=180)


def check(tmp, tenet, container):
    source = ROOT / "examples/locals64/main.sator"
    spec = source.with_name("spec.sator")
    reference = source.with_name("reference.sator")
    compiler = tmp / "portable.wasm"
    kinds = ["wasm", "elf", "ptx", "verilog"]

    def run(*args):
        subprocess.run(args, cwd=tmp, check=True, timeout=600)

    def fixture(label, text):
        file = tmp / (label + ".sator")
        file.write_text(text, encoding="ascii")
        return file

    def emit(src, kind):
        path = src.with_suffix("." + kind).name
        flags = [] if kind == "wasm" else ["--" + kind]
        run("node", ROOT / "tools/opera.mjs", compiler, src, "--portable", "--binary64", *flags,
            "-o", path)
        return tmp / path

    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    run(sys.executable, ROOT / "tools/assemble_opera.py", "--portable", "-o", "all.sator")
    run("node", ROOT / "tools/opera.mjs", "seed.wasm", "all.sator", "-o", compiler)
    files = [emit(source, kind) for kind in kinds]
    alternate = fixture("alternate", source.read_text().replace("x - y", "x + y"))
    other_law = fixture("alternate_law", spec.read_text().replace("a - b", "a + b"))
    other = [emit(alternate, kind) for kind in kinds]
    run(tenet, "verify", source, "--binary64", "--all-inputs", "--contract", spec,
        "--reference", reference, "--unified-wasm", compiler, "--wasm", files[0],
        "--all-targets", *files[1:])
    execute(tmp, files, container)

    def expect(label, p, verdict=None):
        if verdict is not None:
            if p.returncode or p.stdout != "TENET_ACCEPT " + verdict + " 1\n":
                raise SystemExit(f"missing synthetic acceptance for {label}: {p}")
        elif not p.returncode or "TENET_ACCEPT" in p.stdout or "--all-inputs requires matching" not in p.stdout:
            raise SystemExit(f"unexpected synthetic verdict for {label}: {p}")
        print("synthetic", label, "accepted" if verdict else "rejected", p.returncode, flush=True)

    with verifier(binary64=True) as direct:
        def inspect(src, law, web, **target):
            return direct(None, "main", [src], [law], wasm=web, all_inputs=True, **target)

        for i, kind in enumerate(kinds):
            suffix = "" if i == 0 else "-" + kind
            valid = {} if i == 0 else {kind: files[i]}
            expect(kind, inspect(source, spec, files[0], **valid), "binary64-all-inputs" + suffix)
            if i:
                expect("swapped " + kind, inspect(source, spec, files[0], **{kind: other[i]}))
        expect("changed source", inspect(alternate, spec, files[0]))
        expect("changed law", inspect(source, other_law, files[0]))
        expect("swapped Wasm", inspect(source, spec, other[0]))
        code = files[0].read_bytes()
        for label, old, new in [("uninitialized", b"\x21\x06\x20\x06", b"\x21\x06\x20\x07"),
                                ("overwrite", b"\x21\x07", b"\x21\x06"),
                                ("scratch", b"\x21\x06", b"\x21\x02")]:
            if code.count(old) != 1:
                raise SystemExit("missing synthetic mutation site " + label)
            mutated = tmp / (label + ".wasm")
            mutated.write_bytes(code.replace(old, new))
            expect(label, inspect(source, spec, mutated))

        # Even a discarded binding must be checked before its tree can be reused.
        huge = "  t0 = x + y\n" + "".join(f"  t{i+1} = t{i} + t{i}\n" for i in range(7))
        for label, extra in [("expansion", huge), ("unsupported", "  unused = min(x, y)\n")]:
            src = fixture(label, source.read_text().replace("  delta =", extra + "  delta ="))
            expect(label, inspect(src, spec, emit(src, "wasm")))

    with verifier(portable=True) as joint:
        def review(src, law, images, ref=None):
            return joint(src, "main", compiler, *images, contracts=[law], reference=ref)

        expect("alternate with its own law", review(alternate, other_law, other), "portable-binary64-laws")
        expect("valid alternate under original law", review(alternate, spec, other))
        expect("valid alternate under original reference", review(alternate, other_law, other, reference))
        expect("valid alternate package with original source", review(source, other_law, other))
        expect("local reference", review(source, spec, files, source), "portable-binary64-reference-laws")

        p = joint(source, "main", compiler, *files, reference=reference)
        if p.returncode or p.stdout != "TENET_ACCEPT portable-binary64-reference 0\n":
            raise SystemExit(f"missing synthetic reference-only acceptance: {p}")
        print("synthetic reference only accepted", p.returncode, flush=True)
        p = joint(alternate, "main", compiler, *other, reference=reference)
        if not p.returncode or "TENET_ACCEPT" in p.stdout or "mismatched F64 reference" not in p.stdout:
            raise SystemExit(f"unexpected synthetic reference-only verdict: {p}")
        print("synthetic changed program against reference only rejected", p.returncode, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tenet", type=Path)
    parser.add_argument("--linux-container")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="sator-locals64-") as directory:
        check(Path(directory), args.tenet.resolve(), args.linux_container)
