"""Check the linked reader, the generated Wasm and its original contract."""
from pathlib import Path
import subprocess
import sys
import tempfile

from verify import ROOT, verifier


def main(tenet, tmp):
    def run(*args):
        subprocess.run(args, check=True, cwd=tmp, timeout=180)

    compiler = ROOT / "opera/compiler.sator"
    scalar = ROOT / "opera/scalar.sator"
    program = ROOT / "examples/linked/main.sator"
    contract = program.with_name("spec.sator")
    run(tenet.with_name("opera" + tenet.suffix), "bootstrap", "-o", "seed.wasm")
    run("node", ROOT / "tools/opera.mjs", "seed.wasm", compiler, "-o", "second.wasm")
    run("node", ROOT / "tools/check_linked.mjs")
    run("node", ROOT / "tools/opera.mjs", "second.wasm", program, "--linked", "-o", "cli.wasm")
    wasm = tmp / "cli.wasm"
    if wasm.read_bytes() != (tmp / "main.wasm").read_bytes():
        raise SystemExit("CLI and API translations differ")
    with verifier(kernel=True) as review:
        result = review(None, "lower_linked", [compiler, scalar], [], wasm=tmp / "reader.wasm")
        count = sum(p.read_bytes().count(b"kernel def ") for p in [compiler, scalar])
        if result.returncode or result.stdout != f"TENET_ACCEPT kernel-wasm {count}\n":
            raise SystemExit(result.stdout or "linked reader rejected")
        print("linked reader", result.stdout.strip(), flush=True)

    with verifier() as review:
        result = review(None, "main", [program], [contract], wasm=wasm)
        if result.returncode or result.stdout != "TENET_ACCEPT direct-wasm 1\n":
            raise SystemExit(result.stdout or "linked module rejected")
        print("synthetic linked program", result.stdout.strip(), flush=True)
        wrong = tmp / "wrong.sator"
        wrong.write_bytes(program.read_bytes().replace(b"add(x, 1)", b"add(x, 2)"))
        bad = review(None, "main", [wrong], [contract], wasm=wasm)
        if not bad.returncode or "expected the exact unoptimized scalar Wasm module" not in bad.stdout:
            raise SystemExit(bad.stdout or "missed a change inside a called function")
        print("synthetic changed callee", bad.returncode, bad.stdout.strip(), flush=True)

    run(tenet, "evidence", program, "--contract", contract, "--no-opt", "-o", "reference")
    if wasm.read_bytes() != (tmp / "reference/module.wasm").read_bytes():
        raise SystemExit("different linked bytes from Rust")
    print("synthetic linked program matches Rust", wasm.stat().st_size, "bytes")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        main(Path(sys.argv[1]).resolve(), Path(directory))
