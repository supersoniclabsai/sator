"""Review binary64 ELF on all inputs and exercise only the trusted generated files."""
import argparse
import json
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

from check_elf64 import RUN
from check_soft64 import INF, NAN, OPS, SIGN, bits, cases, oracle
from verify import ROOT, verifier


def main(tmp, tenet, container):
    def run(*args):
        subprocess.run(args, cwd=tmp, check=True, timeout=600)

    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    run(sys.executable, ROOT / "tools/assemble_opera.py", "--portable", "-o", "full.sator")
    host = ROOT / "tools/opera.mjs"
    run("node", host, "seed.wasm", "full.sator", "-o", "full.wasm")
    pairs = [(0, SIGN), (SIGN, 0), (1, 2), (1 << 52, bits(2.0)), (INF - 1, INF - 1),
             (INF, INF | SIGN), (INF, 0), (0, 0), (NAN, 1), (2, INF + 1), (NAN, INF + 1),
             (bits(-3.0), bits(5.0)), (bits(1.0), bits(2.0 ** -53))]
    pairs.extend((a, b) for a, b, _ in list(cases())[-16:])
    executions = []
    verified = {}
    with verifier(binary64=True) as verify:
        def review(src, entry, wasm, elf, reject=False):
            result = verify(None, entry, [src], [], wasm=wasm, elf=elf, all_inputs=True)
            if reject:
                if (not result.returncode or "mismatched Wasm or ELF artifact" not in result.stdout
                        or "TENET_ACCEPT" in result.stdout):
                    raise SystemExit(f"unexpected ELF verdict {result}")
                print("synthetic rejection", entry, wasm.name, elf.name, result.returncode, flush=True)
            elif result.returncode or result.stdout != "TENET_ACCEPT binary64-all-inputs-elf 0\n":
                raise SystemExit(f"missing universal ELF verdict {result}")
            else:
                print("ELF accepted for all pairs", elf.name, flush=True)

        for op, entry in [("add", "main"), ("sub", "difference"), ("mul", "product"),
                          ("div", "quotient"), ("min", "main"), ("max", "greater")]:
            src = ROOT / "examples" / ("extrema64" if op in ("min", "max") else "arithmetic64") / "main.sator"
            wasm, elf = tmp / (op + ".wasm"), tmp / (op + ".elf")
            for out, flags in ((wasm, []), (elf, ["--elf"])):
                run("node", host, "full.wasm", src, "--portable", "--binary64", *flags, "--entry", entry, "-o", out)
            review(src, entry, wasm, elf)
            verified[op] = src, entry, wasm, elf
            elf.chmod(0o700)
            for x, y in pairs:
                executions.append((elf.name, [x, y], oracle(x, y, "0")[OPS.index(op)]))
            executions.extend((elf.name, args, None) for args in ([1], [0, 1 << 64], [1, 2, 3]))

        src, entry, wasm, elf = verified["add"]
        _, _, other, other_elf = verified["sub"]
        review(src, entry, other, other_elf, True)
        review(src, entry, wasm, other_elf, True)
        review(src, entry, other, elf, True)
        image = elf.read_bytes()
        for label, offset in [("entry", 162), ("mask", 152), ("arity", 146), ("frame", 384 + 11),
                              ("opcode", image.index(bytes.fromhex("f2410f5807")) + 3),
                              ("padding", len(image) - 1)]:
            changed = tmp / (label + ".bin")
            changed.write_bytes(image[:offset] + bytes([image[offset] ^ 1]) + image[offset+1:])
            review(src, entry, wasm, changed, True)

    (tmp / "cases.json").write_text(json.dumps(executions))
    if container:
        run("docker", "run", "--rm", "--pull", "never", "--network", "none", "-v",
            f"{tmp}:/work:ro", "-w", "/work", container, "python3", "-c", RUN)
    elif sys.platform == "linux" and platform.machine() == "x86_64":
        run(sys.executable, "-c", RUN)
    else:
        raise SystemExit("use --linux-container with an x86-64 capable Linux host")
    src, entry, wasm, elf = verified["div"]
    run(tenet, "verify", src, "--binary64", "--all-inputs", "--entry", entry,
        "--wasm", wasm, "--elf", elf, "--unified-wasm", "full.wasm")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tenet", type=Path)
    parser.add_argument("--linux-container")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="tenet-elf-pairs-") as folder:
        main(Path(folder), args.tenet.resolve(strict=True), args.linux_container)
