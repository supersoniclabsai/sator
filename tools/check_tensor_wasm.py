"""Run the CPU/Wasm tensor comparison and independent Lean review without CUDA."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

from check_tensor_gpu import check, run, vectors, wasm_result
from verify import verifier


def exercise(opts, tmp, verify):
    compiler = opts.compiler
    review_cli = compiler.with_name("tenet" + compiler.suffix)
    total = 0
    for width in (32, 64):
        for entry, template, inputs, want, _ in vectors(width, extended=True):
            stem = f"{entry}{width}"
            source = tmp / (stem + ".sator")
            source.write_text(template.replace("(T,", f"(F{width},") + "\n", encoding="utf8")
            program = tmp / (stem + compiler.suffix)
            payload = b"".join(inputs)
            run(compiler, "build", source, "-o", program)
            cpu = run(program, "--raw", data=payload)
            wasm = wasm_result(opts, tmp, source, entry, template, width, payload)
            check(cpu == wasm == want, f"{stem} CPU, Wasm or reference mismatch")
            module = source.with_suffix(".wasm")
            result = verify(None, entry, [source], [], wasm=module)
            expected = f"TENET_ACCEPT tensor-wasm {module.stat().st_size}\n"
            check(result.returncode == 0 and result.stdout == expected, stem + " " + result.stdout)
            total += len(want)
            print(f"{stem} CPU, Wasm and reference agreed on {len(want)} bytes, {expected.strip()}",
                  flush=True)

    # Mutations include two valid modules. Both map an all-zero input to
    # identical zeros. Observing one matching result cannot certify the code.
    source = tmp / "cancel64.sator"
    module = source.with_suffix(".wasm")
    data = module.read_bytes()
    text = source.read_text(encoding="utf8")
    other = tmp / "other.sator"
    other.write_text(text.replace("sub(", "add("), encoding="utf8")
    altered = tmp / "altered.wasm"
    run(compiler, "build", other, "--target", "wasm", "-o", altered)
    check(altered.read_bytes() != data, "mutated operation is missing")
    node = Path(__file__).with_name("check_tensor_wasm.mjs")
    zeros = bytes(17*8)
    for file in [module, altered]:
        check(run(opts.node, node, file, "cancel", data=zeros) == bytes(16*8),
              "unexpected zero-input output")

    def reject(name, src, file, entry="cancel"):
        result = verify(None, entry, src, [], wasm=file)
        check(result.returncode != 0 and "artifact mismatch" in result.stdout,
              f"{name} unexpected review result {result.stdout}")
        print("rejected", name, flush=True)

    reject("valid module for another operation", [source], altered)
    reject("changed source", [other], module)
    reject("wrong entry", [source], module, "other")
    reject("duplicate declaration", [source, source], module)
    for name, value in [
        ("trailing data", data + b"\x00"),
        ("truncated function", data[:-1]),
        ("changed export", data.replace(b"output_cols", b"output_colx")),
        ("changed magic", bytes([1]) + data[1:]),
        ("different memory", data.replace(bytes([5, 4, 1, 1, 1, 1]), bytes([5, 4, 1, 1, 2, 2]), 1)),
    ]:
        check(value != data, name + " was not modified")
        altered.write_bytes(value)
        reject(name, [source], altered)

    # Both front ends must reject an ambiguous request before invoking Lean.
    for flags in [("--kernel", "--tensor"), ("--tensor", "--kernel")]:
        args = [source, "--entry", "cancel", "--wasm", module, *flags]
        for cmd in ([review_cli, "verify"], [sys.executable, Path(__file__).with_name("verify.py")]):
            p = subprocess.run([*cmd, *args], capture_output=True, timeout=30)
            check(p.returncode > 0 and not p.stdout, "conflicting verifier flags accepted")
    print(f"14 tensor programs, {total} output bytes, 9 changed requests and 4 flag conflicts")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--node", default="node")
    opts = parser.parse_args()
    opts.compiler = opts.compiler.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="sator-wasm-") as work, verifier(tensor=True) as verify:
        exercise(opts, Path(work), verify)


if __name__ == "__main__":
    main()
