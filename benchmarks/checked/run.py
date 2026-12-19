"""Measure checked sweeps on four Linux cores. Requires Python 3.10+, SATOR, Lean and rustc."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import re
from statistics import median
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
SOURCES = {"shift": HERE.parent.parent / "examples/shift.sator",
           "light": HERE / "light.sator", "mixed": HERE / "mixed.sator"}
FLAGS = ["-O", "-Ccodegen-units=1", "--edition=2021", "-Dwarnings"]
SEEDS = (7, 123456789, 4294967295)
VARIANTS = ("separate-1", "fused-1", "separate-4", "fused-4")
MASK = 2**64 - 1


def vector(case, n, seed):
    """Generate a complete raw invocation and its independent serial result."""
    rand = random.Random(seed)
    head = struct.pack("<I", n)
    a, b = rand.getrandbits(64), rand.getrandbits(32)
    if case == "light":
        data = rand.randbytes(n * 4)
        out = bytearray(len(data))
        for i, (v,) in enumerate(struct.iter_unpack("<I", data)):
            struct.pack_into("<I", out, i * 4, v ^ b)
        return head + data + struct.pack("<I", b), out
    if case == "shift":
        left, data = rand.randbytes(n * 8), rand.randbytes(n * 20)
        out = bytearray(len(data))
        rows = zip(struct.iter_unpack("<Q", left), struct.iter_unpack("<QQI", data))
        for i, ((v,), (x, y, flags)) in enumerate(rows):
            struct.pack_into("<QQI", out, i * 20, y, (x + v + a) & MASK, flags)
        return head + left + data + struct.pack("<Q", a), out

    data = rand.randbytes(n * 12)
    out = bytearray(len(data))
    src, dst = n - 1, 0
    last = struct.unpack_from("<Q", data, src * 12)[0]
    for i, (wide, narrow) in enumerate(struct.iter_unpack("<QI", data)):
        x = last if i == dst else wide
        x = ((x * 65537 + a) ^ a) + 101 + (a if i == dst else 0)
        y = ((narrow + b) * 65537) ^ b
        # All operations preserve low bits, so truncating at the end suffices.
        struct.pack_into("<QI", out, i * 12, ((x * 33 ^ 15485863) - a) & MASK,
                         ((y - 1) * 33 + b) & 0xffffffff)
    return head + data + struct.pack("<IIQI", src, dst, a, b), out


def harness(source):
    # Preserve all generated logic. Time only the single call inside run().
    pattern = r"^apply\(&mut mem, &workers[^;\n]*\)\?;$"
    timed, count = re.subn(pattern, r"""std::hint::black_box(&mut mem);
let started = std::time::Instant::now();
\g<0>
let ns = started.elapsed().as_nanos();
std::hint::black_box(&mem);
eprintln!("{ns}");""", source, flags=re.M)
    if count != 1 or source.count("fn main()") != 1:
        raise RuntimeError("unexpected generated entry point")
    return timed.replace("fn main()", "fn original_main()") + "\nfn main() { original_main() }\n"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build(sator, source, work):
    programs, hashes = {}, {"source": digest(source)}
    for mode in ("separate", "fused"):
        original = work / f"{mode}.rs"
        flags = ["--no-opt"] if mode == "separate" else []
        subprocess.run([sator, "rust", source, *flags, "-o", original], check=True, timeout=600)
        timed = work / f"{mode}_apply.rs"
        timed.write_text(harness(original.read_text(encoding="utf8")), encoding="utf8")
        for kind, src in (("apply", timed), ("process", original)):
            exe = src.with_suffix(".exe" if os.name == "nt" else "")
            subprocess.run(["rustc", *FLAGS, src, "-o", exe], check=True, timeout=120)
            programs[mode, kind] = exe
            hashes[src.name], hashes[exe.name] = digest(src), digest(exe)
    return programs, hashes


def pin(cpus):
    os.sched_setaffinity(0, cpus)
    if os.sched_getaffinity(0) != set(cpus):
        raise RuntimeError("could not confirm affinity")


def sample(programs, cpus, variant, kind, vector, trace=False):
    mode, cap = variant.split("-")
    pin(cpus[:int(cap)])
    env = dict(os.environ, ROTAS_THREADS=cap)
    env.pop("ROTAS_CHECKED_STATS", None)
    if trace:
        env["ROTAS_CHECKED_STATS"] = "1"
    data, oracle = vector
    cmd = [programs[mode, kind], "--raw"]
    start = perf_counter_ns()
    result = subprocess.run(cmd, env=env, input=data, capture_output=True, timeout=60)
    elapsed = perf_counter_ns() - start
    if result.returncode or result.stdout != oracle:
        raise RuntimeError(f"{variant} {kind} failed or wrong bytes, stderr {result.stderr!r}")
    if trace:
        return result.stderr.decode().splitlines()
    if kind == "apply" and re.fullmatch(rb"[0-9]+\r?\n", result.stderr):
        return int(result.stderr)
    if kind == "process" and not result.stderr:
        return elapsed
    raise RuntimeError(f"unexpected {kind} diagnostics {result.stderr!r}")


def schedule(programs, cpus, case, variant, n, data):
    lines = sample(programs, cpus, variant, "process", data, trace=True)
    pattern = r"checked rows=(\d+) sweeps=(\d+) cost=(\d+) workers=(\d+)"
    groups = []
    for line in lines:
        match = re.fullmatch(pattern, line)
        if not match:
            raise RuntimeError(f"unexpected worker statistics {line!r}")
        rows, sweeps, cost, workers = map(int, match.groups())
        if rows != n or not 1 <= workers <= min(n, int(variant[-1])):
            raise RuntimeError(f"invalid worker statistics {line!r}")
        groups.append(dict(sweeps=sweeps, cost=cost, workers=workers))
    expected = {"shift": [2], "light": [1], "mixed": [3, 3]}[case]
    if variant.startswith("separate"):
        expected = [1] * sum(expected)
    if [g["sweeps"] for g in groups] != expected:
        raise RuntimeError(f"unexpected groups for {case} {variant}: {lines}")
    return groups


def measure(programs, cpus, kind, inputs):
    def rounds(count):
        results = []
        for i in range(count):
            # Every position in the four-way rotation occurs once per seed.
            order = [VARIANTS[(i + j) % 4] for j in (0, 1, 3, 2)]
            seed = SEEDS[i % len(SEEDS)]
            ns = {v: sample(programs, cpus, v, kind, inputs[seed]) for v in order}
            results.append(dict(seed=seed, order=order, ns=ns))
        return results

    warmups, samples = rounds(2), rounds(12)
    summary = {}
    for v in VARIANTS:
        times = [s["ns"][v] for s in samples]
        summary[v] = dict(median_ns=median(times), min_ns=min(times), max_ns=max(times))
    print(kind, *(f"{v} {s['median_ns']/1e6:.3f} ms" for v, s in summary.items()), flush=True)
    return dict(summary=summary, samples=samples, warmups=warmups)


def benchmark(sator, cpus, case, n):
    print(case, n, "rows", flush=True)
    with TemporaryDirectory(prefix="checked-") as tmp:
        programs, hashes = build(sator, SOURCES[case], Path(tmp))
        inputs = {seed: vector(case, n, seed) for seed in SEEDS}
        teams = {v: schedule(programs, cpus, case, v, n, inputs[SEEDS[0]]) for v in VARIANTS}
        return dict(sha256=hashes, groups=teams,
                    apply=measure(programs, cpus, "apply", inputs),
                    process=measure(programs, cpus, "process", inputs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sator", type=Path, default=Path("target/debug/sator"))
    parser.add_argument("--cpus", required=True, help="four physical cores, e.g. 0,1,2,3")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--rows", type=int, default=262143)
    args = parser.parse_args()
    if sys.platform != "linux" or sys.version_info < (3, 10):
        parser.error("requires Linux and Python 3.10 or newer")
    if not 2 <= args.rows <= 262143 or args.out.exists():
        parser.error("use 2..262143 rows and a new output file")
    cpus = [int(i) for i in args.cpus.split(",")]
    initial = os.sched_getaffinity(0)
    if len(cpus) != 4 or len(set(cpus)) != 4 or not set(cpus) <= initial:
        parser.error("select four different CPUs inside the affinity mask")
    cores = []
    for cpu in cpus:
        root = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology")
        cores.append(tuple(int((root / k).read_text()) for k in ("physical_package_id", "core_id")))
    if len(set(cores)) != 4:
        parser.error("each CPU must belong to a distinct physical core")
    sator = args.sator.resolve(strict=True)
    lean = os.environ.get("SATOR_LEAN", "lean")
    versions = {tool: subprocess.check_output([cmd, "--version"], text=True).strip()
                for tool, cmd in (("rustc", "rustc"), ("lean", lean))}
    info = Path("/proc/cpuinfo").read_text().splitlines()
    model = next((s.split(":", 1)[1].strip() for s in info if s.startswith("model name")), "unknown")
    report = dict(cpu=model, cpus=cpus, package_core=cores, rows=args.rows, versions=versions,
                  flags=FLAGS, sator_sha256=digest(sator), runner_sha256=digest(Path(__file__)))
    try:
        report["cases"] = {}
        for case in SOURCES:
            pin(cpus)
            report["cases"][case] = benchmark(sator, cpus, case, args.rows)
    finally:
        pin(initial)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open("x", encoding="utf8") as out:
        json.dump(report, out, indent=1)
        out.write("\n")


if __name__ == "__main__":
    main()
