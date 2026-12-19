"""Compare generated dense layers and a fixed-shape Rust loop on Linux."""
import argparse
import hashlib
import itertools
import json
import operator
import os
from pathlib import Path
import platform
import random
import re
import statistics
import struct
import subprocess
import tempfile
import time


HERE = Path(__file__).resolve().parent
FLAGS = ["--edition=2021", "-Dwarnings", "-Cstrip=symbols", "-Ccodegen-units=1", "-O"]
SEEDS = [7, 123456789, 4294967295]
SQUARE = ("F32", 256, 256, 256)
CASES = [SQUARE, ("F32", 131, 193, 173), ("F32", 255, 257, 259),
         ("F64", 256, 256, 256), ("F64", 131, 193, 173)]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pin(cpus):
    os.sched_setaffinity(0, cpus)
    if os.sched_getaffinity(0) != set(cpus):
        raise RuntimeError("CPU affinity mismatch")


def fixture(case, seed):
    kind, m, k, n = case
    rng = random.Random(seed)
    x = [[rng.randrange(-8, 9) for _ in range(k)] for _ in range(m)]
    w = [[rng.randrange(-8, 9) for _ in range(n)] for _ in range(k)]
    bias = [rng.randrange(-32, 33) for _ in range(n)]
    cols = list(zip(*w))
    y = [max(0, sum(map(operator.mul, row, col)) + b)
         for row in x for col, b in zip(cols, bias)]
    code = "f" if kind == "F32" else "d"

    def pack(values):
        return struct.pack(f"<{len(values)}{code}", *values)

    return pack([v for row in x + w + [bias] for v in row]), pack(y)


def source(case):
    kind, m, k, n = case
    if case == SQUARE:
        return (HERE / "layer.sator").read_text()
    return (f"def main(x: Tensor({kind}, {m}, {k}), w: Tensor({kind}, {k}, {n}), "
            f"bias: Tensor({kind}, 1, {n})): Tensor({kind}, {m}, {n})\n"
            "  relu(add(matmul(x, w), bias))\nend\n")


def call(program):
    start = program.index("    execute(\n")
    end = program.index("    write_result(io::stdout()", start)
    return program[start:end]


RUST_CALL = "    layer(&inputs, &mut output, threads);\n"


def rust_control(program, case):
    # Keep the generated transport, argument checks and result allocation.
    kind, m, k, n = case
    code = (HERE / "layer.rs").read_text()
    if (m, k, n) != SQUARE[1:]:
        code = code.replace("const D: usize = 256;", f"const D: usize = {n};")
        code = code.replace("x: &[[f32; D]]", f"x: &[[f32; {k}]]")
        code = code.replace("inputs[0].as_chunks::<D>", f"inputs[0].as_chunks::<{k}>")
        code = code.replace("D.div_ceil(team)", f"{m}usize.div_ceil(team)")
    if kind == "F64":
        code = code.replace("0x7fc00000", "0x7ff8000000000000").replace("f32", "f64")
    driver = program.replace(call(program), RUST_CALL)
    driver = driver.replace("    let mut work = buffer(WORKSPACE)?;\n", "")
    return "#![allow(dead_code, unused_imports)]\n" + driver + "\n" + code


def timed(program):
    invocation = RUST_CALL if RUST_CALL in program else call(program)
    if program.count(invocation) != 1:
        raise RuntimeError("unexpected tensor driver")
    return program.replace(invocation, """    std::hint::black_box(&inputs);
    std::hint::black_box(&mut output);
    let start = std::time::Instant::now();
""" + invocation + """    let ns = start.elapsed().as_nanos();
    std::hint::black_box(&output);
    eprintln!("{ns}");
""")


def build(folder, programs, boundary):
    executables = {}
    flags = FLAGS + (["-Ctarget-cpu=native"] if boundary == "native" else [])
    for name, code in programs.items():
        src = folder / (name + ".rs")
        src.write_text(code if boundary == "process" else timed(code))
        exe = folder / name
        subprocess.run(["rustc", *flags, src, "-o", exe], check=True, timeout=120)
        executables[name] = exe
    return executables


def sample(exe, data, answer, team, boundary):
    env = dict(os.environ, ROTAS_THREADS=str(team))
    start = time.perf_counter_ns()
    result = subprocess.run([exe, "--raw"], input=data, env=env, capture_output=True,
                            check=True, timeout=60)
    elapsed = time.perf_counter_ns() - start
    if result.stdout != answer:
        raise AssertionError((exe.name, len(result.stdout), sha(result.stdout), sha(answer)))
    if boundary == "process":
        if result.stderr:
            raise RuntimeError(result.stderr)
        return elapsed
    if not re.fullmatch(rb"[0-9]+\n", result.stderr):
        raise RuntimeError(result.stderr)
    return int(result.stderr)


def measure(executables, vectors, cpus, boundary):
    pin(cpus)
    orders = list(itertools.permutations(executables))
    warmup, samples = [], []
    for i in range(-3, len(orders) * len(SEEDS)):
        index = i % len(SEEDS)
        order = orders[(i // len(SEEDS) + index) % len(orders)]
        ns = {name: sample(executables[name], *vectors[index], len(cpus), boundary)
              for name in order}
        (warmup if i < 0 else samples).append(dict(seed=SEEDS[index], order=order, ns=ns))
    medians = {name: statistics.median(row["ns"][name] for row in samples)
               for name in executables}
    print(boundary, len(cpus), *(f"{k}={v/1e6:.4f}ms" for k, v in medians.items()), flush=True)
    return dict(median_ns=medians, warmup=warmup, samples=samples)


def run(args, folder, case):
    pin(args.cpus)
    src = folder / "layer.sator"
    src.write_text(source(case))
    programs = {key: subprocess.check_output([exe, "rust", src], text=True, timeout=60)
                for key, exe in [("previous", args.previous), ("current", args.current)]}
    programs["rust"] = rust_control(programs["current"], case)
    vectors = [fixture(case, seed) for seed in SEEDS]
    manifest = [dict(seed=seed, input_bytes=len(data), output_bytes=len(answer),
                     input_sha256=sha(data), output_sha256=sha(answer))
                for seed, (data, answer) in zip(SEEDS, vectors)]
    print(*case, flush=True)
    runs = {}
    for boundary in (["execute", "process", "native"] if case == SQUARE else ["execute", "process"]):
        pin(args.cpus)
        executables = build(folder, programs, boundary)
        runs[boundary] = {team: measure(executables, vectors, args.cpus[:team], boundary)
                          for team in [1, 4]}
    return dict(shape=case, source_sha256=sha(src.read_bytes()), vectors=manifest,
                program_sha256={k: sha(v.encode()) for k, v in programs.items()}, runs=runs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--previous", required=True, type=Path)
    parser.add_argument("--current", required=True, type=Path)
    parser.add_argument("--cpus", required=True, help="four physical cores, e.g. 0,1,2,3")
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    args.cpus = list(map(int, args.cpus.split(",")))
    if len(args.cpus) != 4 or not set(args.cpus) <= os.sched_getaffinity(0):
        parser.error("choose four CPUs within the allowed affinity mask")
    cores = []
    for i in args.cpus:
        root = Path(f"/sys/devices/system/cpu/cpu{i}/topology")
        cores.append(tuple(int((root / key).read_text()) for key in ("physical_package_id", "core_id")))
    if len(set(cores)) != 4:
        parser.error("choose one logical CPU per physical core")
    model = next(s.split(":", 1)[1].strip() for s in Path("/proc/cpuinfo").read_text().splitlines()
                 if s.startswith("model name"))
    report = dict(cpus=args.cpus, package_core=cores, model=model, machine=platform.machine(),
                  rustc=subprocess.check_output(["rustc", "-Vv"], text=True).strip(),
                  python=platform.python_version(), flags=FLAGS, seeds=SEEDS,
                  files={name: sha((HERE / name).read_bytes()) for name in
                         ["layer.rs", "layer.sator", "run.py"]})
    with tempfile.TemporaryDirectory() as tmp:
        report["cases"] = [run(args, Path(tmp), case) for case in CASES]
    args.out.write_text(json.dumps(report, separators=(",", ":")) + "\n", encoding="utf8")


if __name__ == "__main__":
    main()
