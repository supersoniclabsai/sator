"""Check the self-hosted binary64 compiler on synthetic U32 rotation cases."""
import argparse
import json
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tempfile

from check_elf64 import RUN
from check_rtl64 import simulate
from check_soft64 import INF, NAN, SIGN, bits
from verify import ROOT, verifier

NODE = """
const fs = require('node:fs');
const {main} = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[1]))).exports;
const input = fs.readFileSync(0);
const output = Buffer.alloc(input.length / 3);
for (let i = 0; i < input.length; i += 12)
  output.writeUInt32LE(main(input.readDoubleLE(i), input.readUInt32LE(i+8)) >>> 0, i/3);
process.stdout.write(output);
"""


def rotate(x, n):
    # Canonicalize NaNs, then rotate by slicing a duplicated word.
    if (x & (SIGN - 1)) > INF:
        x = NAN
    word = x & 0xffffffff
    pair = (word << 32) | word
    return ((pair >> (32 - n % 32)) & 0xffffffff) ^ (x >> 32)


def wasm(image, rows):
    data = b"".join(struct.pack("<QI", *args) for args, _ in rows)
    actual = subprocess.check_output(["node", "-e", NODE, image], input=data, timeout=30)
    if actual != b"".join(struct.pack("<I", v) for _, v in rows):
        raise SystemExit(f"{image.name}: synthetic Wasm rotation mismatch")
    print("synthetic Wasm", image.name, len(rows), "passed", flush=True)


def execute(tmp, web, elf, rtl, container):
    counts = [*range(32), 32, 33, 63, 64, 65, 0xffffffff]
    values = [0, SIGN, 1, SIGN+1, bits(1.)+1, bits(-2.)+0x80000001, INF-1,
              INF, SIGN|INF, INF+1, NAN, SIGN|NAN|42]
    rows = [([x, n], rotate(x, n)) for x in values for n in counts]
    wasm(web, rows)
    simulate(tmp, rtl, rows)
    simulate(tmp, rtl, [row for row in rows if row[0][0] == values[5]], mapped=True)
    # Only execute the output built locally from the trusted fixture.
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


def expect(label, p, *, accept=None, reject=None):
    if accept is not None:
        if p.returncode or p.stdout != f"TENET_ACCEPT {accept}\n":
            raise SystemExit(f"missing acceptance for {label}: {p}")
    elif not p.returncode or "TENET_ACCEPT" in p.stdout or reject not in p.stdout:
        raise SystemExit(f"missing rejection for {label}: {p}")
    print("synthetic", label, "accepted" if accept else "rejected", p.returncode, flush=True)


def replace(src, dest, old, new, count=1):
    data = src.read_bytes()
    if data.count(old) != count:
        raise SystemExit(f"unexpected mutation sites in {src.name} for {old!r}")
    dest.write_bytes(data.replace(old, new))
    return dest


def check(tmp, tenet, container):
    src = ROOT / "examples/shifts64/main.sator"
    law = src.with_name("spec.sator")
    opera = tenet.with_name("opera" + tenet.suffix)
    compiler = tmp / "portable.wasm"
    host = ["node", ROOT / "tools/opera.mjs"]
    evidence = tmp / "evidence"
    value, args = "1072693250", ["1.0000000000000002", "33"]

    def run(*cmd):
        subprocess.run(cmd, cwd=tmp, check=True, timeout=1800)

    def emit(source, kind):
        output = tmp / f"{source.stem}.{kind}"
        flags = [] if kind == "wasm" else ["--" + kind]
        run(*host, compiler, source, "--portable", "--binary64", *flags, "-o", output)
        return output

    run(opera, "bootstrap", "-o", "seed.wasm")
    run(sys.executable, ROOT / "tools/assemble_opera.py", "--portable", "-o", "portable.sator")
    run(*host, "seed.wasm", "portable.sator", "-o", compiler)
    run(*host, compiler, "portable.sator", "-o", "rebuilt.wasm")
    if compiler.read_bytes() != (tmp / "rebuilt.wasm").read_bytes():
        raise SystemExit("OPERA failed to reproduce itself")
    web, elf, ptx, rtl = [emit(src, kind) for kind in ("wasm", "elf", "ptx", "verilog")]
    run(opera, "build", src, "--target", "wasm", "-o", "rust.wasm")
    if web.read_bytes() != (tmp / "rust.wasm").read_bytes():
        raise SystemExit("Rust and SATOR emitted different Wasm")
    run(tenet, "evidence", src, "--contract", law, "--binary64", "-o", evidence)
    execute(tmp, web, elf, rtl, container)

    # On this input both programs satisfy the same law and yield the same U32.
    # The alternate evidence and Wasm must still be bound to their own source.
    other = replace(src, tmp / "other.sator", b"lo << n", b"lo >> n")
    alternate = emit(other, "wasm")
    other_bundle = tmp / "other"
    run(tenet, "evidence", other, "--contract", law, "--binary64", "-o", other_bundle)
    same = (str(rotate(bits(1.)+1, 32)), [args[0], "32"])
    for image in (web, alternate):
        wasm(image, [([bits(1.)+1, 32], int(same[0]))])

    with verifier(binary64=True) as review:
        def inspect(source=src, spec=law, obs=(value, args), image=web, bundle=None, **device):
            return review(bundle, "main", [source], [spec], obs, wasm=image, **device)

        expect("evidence", inspect(bundle=evidence), accept="binary64-wasm 1")
        expect("original", inspect(obs=same), accept="direct-binary64-wasm 1")
        expect("alternate", inspect(other, obs=same, image=alternate, bundle=other_bundle),
               accept="binary64-wasm 1")
        binding = "binary64 source, contract or IR mismatch"
        expect("alternate evidence for original", inspect(obs=same, image=alternate, bundle=other_bundle),
               reject=binding)
        mismatch = "binary64 Wasm artifact mismatch"
        expect("alternate Wasm", inspect(obs=same, image=alternate), reject=mismatch)
        expect("different source", inspect(other, obs=same), reject=mismatch)
        expect("result", inspect(obs=("1072693249", args)), reject="binary64 result mismatch")
        bad_law = replace(law, tmp / "bad.sator", b"n & 31", b"n & 30")
        expect("contract", inspect(spec=bad_law), reject="binary64 contract false")
        for path, old, new, reason in [
                ("source.ir", b"32:<<", b"32:>>", binding),
                ("module.rs", b".wrapping_shl", b".wrapping_shr", "binary64 Rust artifact mismatch")]:
            file = evidence / path
            original = file.read_bytes()
            replace(file, file, old, new)
            expect(path, inspect(bundle=evidence), reject=reason)
            file.write_bytes(original)

        signed = replace(web, tmp / "signed.wasm", b"\x6b\x76", b"\x6b\x75")
        expect("signed Wasm shift", inspect(image=signed), reject=mismatch)
        for label, target, image, old, new, count in [
                ("ELF", "elf", elf, b"\xd3\xe0", b"\xd3\xe8", 1),
                ("PTX", "ptx", ptx, b"and.b32 %v, %v, 31;\n", b"", 2),
                ("ROM", "verilog", rtl, b"ins=72'h74", b"ins=72'h76", 1),
                ("RTL", "verilog", rtl, b"x[31:0] << y[4:0]", b"x[31:0] >> y[4:0]", 1)]:
            changed = replace(image, tmp / ("bad." + label), old, new, count)
            title = "Verilog" if target == "verilog" else label
            expect(label, inspect(**{target: image}), accept=f"direct-binary64-{target} 1")
            expect("changed " + label, inspect(**{target: changed}), reject=f"binary64 {title} artifact")

        for i, expr in enumerate([b"x << n", b"lo << x", b"true >> false", b"x >> x"]):
            invalid = replace(src, tmp / f"invalid{i}.sator", b"lo << n", expr)
            output = invalid.with_suffix(".wasm")
            p = subprocess.run([*host, compiler, invalid, "--portable", "--binary64", "-o", output],
                               cwd=tmp, capture_output=True, text=True, timeout=60)
            if not p.returncode or "SATOR rejected input" not in p.stderr or output.exists():
                raise SystemExit(f"missing OPERA rejection for {expr}: {p}")
            expect(expr, inspect(invalid), reject="unsupported binary64 operands")

    run(tenet, "verify", src, "--binary64", "--contract", law, "--result", value,
        "--unified-wasm", compiler, "--wasm", web, "--all-targets", elf, ptx, rtl, "--", *args)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tenet", type=Path)
    parser.add_argument("--linux-container")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory).resolve(), options.tenet.resolve(), options.linux_container)
