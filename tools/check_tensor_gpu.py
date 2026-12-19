"""Exercise standalone tensor programs on a compatible CUDA device."""
import argparse
import math
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile


def check(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def run(*command, data=b"", failure=None, env=None):
    result = subprocess.run(command, input=data, capture_output=True, timeout=180, env=env)
    err = result.stderr.decode(errors="replace")
    if failure is None:
        check(result.returncode == 0, f"{command[0]} failed ({result.returncode}) {err}")
        return result.stdout
    check(result.returncode > 0 and not result.stdout and failure in err,
          f"expected a clean {failure!r} error, status {result.returncode}, "
          f"{len(result.stdout)} bytes on stdout, stderr {err!r}")


def vectors(width):
    """Use integer or exact binary rational oracles independent of generated code."""
    fmt = "<f" if width == 32 else "<d"
    size = width // 8
    frac = 23 if width == 32 else 52
    sign = 1 << (width - 1)
    infinity = sign - (1 << frac)
    nan = infinity | (1 << (frac - 1))
    one = int.from_bytes(struct.pack(fmt, 1), "little")
    words = [0, sign, 1, sign + 1, (1 << frac) - 1, 1 << frac,
             infinity - 1, sign + infinity - 1, infinity, sign + infinity,
             infinity + 1, sign + infinity + 7, nan, sign + nan + 1,
             one - 1, one + 1, sign + one + 3, 0x1a0d0a]
    raw = b"".join(x.to_bytes(size, "little") for x in words)
    canon = b"".join((nan if (x % sign) > infinity else x).to_bytes(size, "little")
                     for x in words)
    yield "identity", "def identity(x:Tensor(T,3,6)):Tensor(T,3,6)\n  x\nend", [raw], canon, 6

    def pack(xs):
        return b"".join(struct.pack(fmt, x) for x in xs)

    # A fused multiply-add or excessive precision changes the first dot.
    # The other rows detect width changes and a flushed subnormal.
    eps = 2.0 ** (-13 if width == 32 else -27)
    ulp = 2.0 ** -frac
    tiny = struct.unpack(fmt, (1).to_bytes(size, "little"))[0]
    a = [1, 1 + eps, 1 + ulp, 1, 0, tiny]
    b = [-1, 1 - eps]
    dot = "def dot(a:Tensor(T,3,2),b:Tensor(T,2,1)):Tensor(T,3,1)\n  matmul(a,b)\nend"
    yield "dot", dot, [pack(a), pack(b)], pack([0, -eps-ulp, tiny]), 1

    # Partial tiles in each dimension, fused epilogue, a private workspace
    # and a final transpose. All intermediate values are exactly representable.
    x = [i * 37 % 23 - 11 for i in range(17*19)]
    w = [i * 13 % 17 - 8 for i in range(19*33)]
    bias = [i % 11 - 5 for i in range(33)]
    values = []
    for j in range(33):
        for i in range(17):
            total = sum(x[i*19+k] * w[k*33+j] for k in range(19))
            values.append(max(total + bias[j], 0) / 8)
    layer = """def layer(x:Tensor(T,17,19),w:Tensor(T,19,33),b:Tensor(T,1,33),k:Tensor(T,1,1)):Tensor(T,33,17)
  z = relu(add(matmul(x,w),b))
  transpose(mul(z,k))
end"""
    yield "layer", layer, [pack(x), pack(w), pack(bias), pack([0.125])], pack(values), 17


def text_bytes(data, fmt, cols):
    check(data.endswith(b"\n") and b"\r" not in data, "missing final LF or unexpected CR")
    words = []
    for row in data[:-1].split(b"\n"):
        fields = row.split(b",")
        check(len(fields) == cols, "incorrect row layout")
        for field in fields:
            value = float(field)
            if math.isnan(value):
                check(field == b"NaN", "noncanonical text NaN")
            words.append(struct.pack(fmt, value))
    return b"".join(words)


def exercise(options, path, width, entry, src, inputs, oracle, cols):
    fmt = "<f" if width == 32 else "<d"
    prec = ".9g" if width == 32 else ".17g"
    args = [",".join(format(x, prec) for x, in struct.iter_unpack(fmt, row))
            for row in inputs]
    raw = b"".join(inputs)
    stem = f"{entry}{width}"
    file = path / (stem + ".sator")
    suffix = ".exe" if os.name == "nt" else ""
    program = path / (stem + suffix)
    native = path / (stem + "-cpu" + suffix)
    header = f"build do\n  gpu :{options.arch}\nend\n"
    file.write_text(header + src.replace("(T,", f"(F{width},") + "\n", encoding="utf8")
    compiler = options.compiler
    cpu = run(compiler, "tensor", file, "--", *args)
    check(text_bytes(cpu, fmt, cols) == oracle, f"{stem} CPU disagrees with oracle")
    run(compiler, "build", file, "-o", native)
    run(compiler, "build", file, "--target", "cuda", "-o", program)
    image = path / (stem + ".cubin")
    run(compiler, "cubin", file, "-o", image)
    check(image.read_bytes() in program.read_bytes(), f"{stem} missing native image")
    # The program now has neither source nor a sidecar image.
    file.unlink()
    image.unlink()
    cpu_raw = run(native, "--raw", data=raw)
    check(cpu_raw == oracle and text_bytes(run(native, *args), fmt, cols) == oracle,
          f"{stem} standalone CPU disagrees with oracle")
    run(program, "--raw", data=raw[:-1], failure="truncated")
    run(program, "--raw", data=raw+b"\0", failure="trailing")
    run(program, "--raw", "1", failure="no matrix arguments")
    run(program, *args[:-1], failure="number of input matrices")
    run(program, *args[:-1], args[-1]+",", failure="invalid tensor")
    run(program, "--raw", data=raw, env=dict(os.environ, CUDA_VISIBLE_DEVICES="-1"),
        failure="driver failed")
    for trial in range(3):
        got = run(program, "--raw", data=raw)
        check(got == cpu_raw, f"{stem} raw mismatch in trial {trial}")
    check(text_bytes(run(program, *args), fmt, cols) == oracle, f"{stem} CSV mismatch")
    if options.sanitize:
        log = path / (stem + ".log")
        got = run("compute-sanitizer", "--tool", "memcheck", "--leak-check", "full",
                  "--error-exitcode", "9", "--log-file", log, program, "--raw", data=raw)
        report = log.read_text(encoding="utf8")
        check("ERROR SUMMARY: 0 errors" in report and got == oracle, f"{stem} {report}")
    print(f"{stem} CPU + GPU passed, {len(oracle)} bytes, three raw trials, CSV, six negative cases"
          + (", memcheck" if options.sanitize else ""), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--arch", default="native", help="native or a target such as sm_75")
    parser.add_argument("--sanitize", action="store_true")
    options = parser.parse_args()
    options.compiler = options.compiler.resolve(strict=True)
    if options.arch == "native":
        cap = run("nvidia-smi", "--query-gpu=compute_cap", "--format=csv,noheader")
        options.arch = "sm_" + cap.decode().splitlines()[0].strip().replace(".", "")
    check(re.fullmatch(r"sm_[0-9]{2,3}", options.arch), "invalid GPU architecture")
    with tempfile.TemporaryDirectory(prefix="sator-tensor-") as work:
        for width in (32, 64):
            for case in vectors(width):
                exercise(options, Path(work), width, *case)


if __name__ == "__main__":
    main()
