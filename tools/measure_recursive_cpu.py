"""Measure whole CPU net programs and repeated evaluations on four Linux CPUs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import tempfile
import time

from check_recursive_gpu import FIB, MASK, MIX, PARITY, TRI, fib, mix, tri


CASES = [
    ("fib", FIB, fib, 23),
    ("mix", MIX, mix, 14),
    ("parity", PARITY, lambda n: fib(n) & 1, 22),
    ("tri", TRI, tri, 9),
    ("small", FIB, fib, 9),
]
SEEDS = [7, 123456789, MASK]
ROUNDS = 24
RUSTC = os.environ.get("SATOR_RUSTC", "rustc")
FLAGS = ["--edition=2021", "-Dwarnings", "-Cstrip=symbols", "-Ccodegen-units=1", "-O"]

# Keep the generated evaluate() and all code it calls, including argument
# decoding, worker creation, admission checks and result handling.
REPEAT = """
fn main() {
    let answer = evaluate().unwrap();
    let start = std::time::Instant::now();
    for _ in 0..REPETITIONS {
        assert_eq!(std::hint::black_box(evaluate().unwrap()), answer);
    }
    let ns = start.elapsed().as_nanos();
    println!("{answer} {ns}");
}
"""


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build(compiler, root, source, repeats):
    src, app = root / "net.sator", root / "net"
    rust, loop = root / "driver.rs", root / "driver"
    src.write_text(source, encoding="utf-8")
    subprocess.run([compiler, "build", src, "-o", app], check=True, timeout=120)
    code = subprocess.check_output([compiler, "rust", src], text=True, timeout=60)
    body, marker, _ = code.rpartition("\nfn main() -> std::process::ExitCode {")
    if not marker or "fn evaluate() -> Result<u32>" not in body:
        raise RuntimeError("unexpected generated net driver")
    rust.write_text(body + REPEAT.replace("REPETITIONS", str(repeats)), encoding="utf-8")
    subprocess.run([RUSTC, *FLAGS, rust, "-o", loop], check=True, timeout=120)
    return app, loop


def invoke(exe, args, threads, stats=False):
    env = dict(os.environ, ROTAS_THREADS=str(threads))
    env.pop("ROTAS_NET_CPU_STATS", None)
    if stats:
        env["ROTAS_NET_CPU_STATS"] = "1"
    command = [exe, *map(str, args)]
    start = time.perf_counter_ns()
    p = subprocess.run(command, capture_output=True, timeout=30, env=env, check=True)
    elapsed = time.perf_counter_ns() - start
    if not stats and p.stderr:
        raise AssertionError(p)
    return p, elapsed


def verify(app, args, expected, small):
    diagnostics = {}
    for threads in [1, 4]:
        p, _ = invoke(app, args, threads, True)
        m = re.fullmatch(rb"recursive CPU workers=(\d+) frontier=(\d+) interactions=(\d+)\n",
                         p.stderr)
        if p.stdout != f"{expected}\n".encode() or not m:
            raise AssertionError(p)
        workers, frontier, ticks = map(int, m.groups())
        if workers != (1 if small else threads) or workers > frontier:
            raise AssertionError((threads, p))
        diagnostics[threads] = dict(workers=workers, frontier=frontier, interactions=ticks)
    if diagnostics[1]["interactions"] != diagnostics[4]["interactions"]:
        raise AssertionError(diagnostics)
    return diagnostics


def measure(compiler, directory, name, source, oracle, depth):
    root = directory / name
    root.mkdir()
    repeats = 128 if name == "small" else 12
    app, loop = build(compiler, root, source, repeats)
    inputs = [(depth, s) for s in SEEDS] if name in {"mix", "tri"} else [(depth,)]
    answers = [oracle(*args) for args in inputs]
    diagnostics = verify(app, inputs[0], answers[0], name == "small")
    result = dict(diagnostics=diagnostics, program_sha256=digest(app),
                  driver_sha256=digest(loop), source_sha256=digest(root / "net.sator"))
    for mode, exe, count in [("process", app, 1), ("repeated", loop, repeats)]:
        samples = []
        for i in range(-2, ROUNDS):
            args, expected = inputs[i % len(inputs)], answers[i % len(inputs)]
            for threads in ([1, 4] if i % 2 == 0 else [4, 1]):
                p, ns = invoke(exe, args, threads)
                if mode == "repeated":
                    m = re.fullmatch(rb"(\d+) (\d+)\n", p.stdout)
                    if not m or int(m[1]) != expected:
                        raise AssertionError(p)
                    ns = int(m[2])
                elif p.stdout != f"{expected}\n".encode():
                    raise AssertionError(p)
                if i >= 0:
                    samples.append(dict(pair=i, args=args, threads=threads,
                                        answer=expected, elapsed_ns=ns))
        med = {t: statistics.median(s["elapsed_ns"] for s in samples
                                   if s["threads"] == t) / count for t in [1, 4]}
        result[mode] = dict(calls=count, samples=samples, median_ns_per_call=med)
        print(f"{name:7} {mode:8} 1T {med[1]/1e6:.4f} ms  4T {med[4]/1e6:.4f} ms  "
              f"ratio {med[1]/med[4]:.3f}", flush=True)
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("compiler", type=Path)
    ap.add_argument("--cpus", required=True, help="four logical CPU numbers, comma separated")
    ap.add_argument("--out", type=Path, help="JSON report including all raw times")
    options = ap.parse_args()
    cpus = {int(n) for n in options.cpus.split(",")}
    if len(cpus) != 4 or not cpus <= os.sched_getaffinity(0):
        ap.error("choose four distinct, available Linux CPUs")
    os.sched_setaffinity(0, cpus)
    if os.sched_getaffinity(0) != cpus:
        ap.error("failed to set CPU affinity")
    compiler = options.compiler.resolve(strict=True)
    info = Path("/proc/cpuinfo").read_text().splitlines()
    model = next((s.split(":", 1)[1].strip() for s in info if s.startswith("model name")), None)
    report = dict(cpus=sorted(cpus), model=model, compiler_sha256=digest(compiler),
                  rustc=subprocess.check_output([RUSTC, "-V"], text=True).strip(),
                  flags=FLAGS, rounds=ROUNDS, cases={})
    with tempfile.TemporaryDirectory(prefix="sator-net-cpu-") as tmp:
        for case in CASES:
            report["cases"][case[0]] = measure(compiler, Path(tmp), *case)
    if options.out:
        options.out.write_text(json.dumps(report, separators=(",", ":")) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
