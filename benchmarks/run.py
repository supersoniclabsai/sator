"""Compare standalone CPU kernels on Linux using Python 3.10 or newer."""

import argparse
from contextlib import nullcontext
import hashlib
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from oracle import expected

HERE = Path(__file__).resolve().parent
CASES = ("dot", "nearest", "spring")
LANGUAGES = ("SATOR", "C", "Rust", "Go")
THREADS = (1, 4)
SEEDS = (7, 123456789, 4294967295)
SMALL = (
    (0, 0, 0), (0, 3, 4294967295), (1, 0, 4294967295), (1, 1, 0),
    (17, 7, 4294967295), (67, 3, 2147483648), (257, 9, 7),
)
# Williams square. Stepping through three seeds visits each row once per seed.
ORDERS = [
    [LANGUAGES[(i + offset) % 4] for offset in (0, 1, 3, 2)]
    for i in range(4)
]
BUILD = {
    **{f"st-{c}": ["sator", "build", "kernels.sator", "--entry", c, "-o", f"st-{c}"] for c in CASES},
    "c": ["gcc", "-std=c11", "-O3", "-fopenmp", "-ffp-contract=off", "kernels.c", "-o", "c"],
    "rust": ["rustc", "--edition=2021", "-O", "-Ccodegen-units=1", "-Cstrip=symbols",
             "kernels.rs", "-o", "rust"],
    "go": ["go", "build", "-o", "go", "kernels.go"],
}
BUILD_ENV = {"SATOR_RUSTC": "rustc", "GOAMD64": "v1", "CGO_ENABLED": "0", "GOFLAGS": ""}


def arguments():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cpus", required=True, help="four logical CPUs on separate cores, e.g. 8,9,10,11")
    p.add_argument("--sator", type=Path, default=Path("target/release/sator"))
    p.add_argument("--out", type=Path, default=Path("target/results.json"), help="new JSON file")
    p.add_argument("--work", type=Path, help="keep executables in this directory")
    p.add_argument("--reuse", action="store_true", help="verify and reuse the binaries in --work")
    p.add_argument("--groups", type=int, default=32768)
    p.add_argument("--steps", type=int, default=128)
    p.add_argument("--timeout", type=int, default=60, help="seconds per kernel invocation")
    a = p.parse_args()
    if sys.platform != "linux" or sys.version_info < (3, 10):
        p.error("requires Linux and Python 3.10 or newer")
    try:
        a.cpus = [int(x) for x in a.cpus.split(",")]
    except ValueError:
        p.error("--cpus requires comma-separated integers")
    if len(a.cpus) != 4 or len(set(a.cpus)) != 4 or not set(a.cpus).issubset(os.sched_getaffinity(0)):
        p.error("choose four distinct CPUs within the current affinity mask")
    if not (0 <= a.groups < 2**32 and 0 <= a.steps < 2**32 and a.timeout > 0):
        p.error("groups and steps must be unsigned 32-bit integers and timeout must be positive")
    if a.reuse and not a.work:
        p.error("--reuse requires --work")
    if a.out.exists():
        p.error("output already exists, choose a new --out path")
    a.sator = a.sator.resolve(strict=True)
    return a


def pin(cpus):
    os.sched_setaffinity(0, cpus)
    if os.sched_getaffinity(0) != set(cpus):
        raise RuntimeError(f"could not confirm affinity for {cpus}")


def host(cpus):
    info = Path("/proc/cpuinfo").read_text().splitlines()
    model = next((s.split(":", 1)[1].strip() for s in info if s.startswith("model name")), "unknown")
    cores = []
    for cpu in cpus:
        topology = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology")
        files = [topology / field for field in ("physical_package_id", "core_id")]
        if all(f.is_file() for f in files):
            cores.append([int(f.read_text()) for f in files])
    if len(cores) == 4 and len(set(map(tuple, cores))) != 4:
        raise RuntimeError("choose logical CPUs on four separate physical cores")
    return {"os": "Linux", "machine": platform.machine(), "cpu_model": model,
            "package_core": cores if len(cores) == 4 else None}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prepare(a, work):
    env = dict(os.environ, **BUILD_ENV)

    def version(*cmd):
        return subprocess.check_output(cmd, env=env, text=True, timeout=30).splitlines()[0]

    versions = {"SATOR": version(a.sator, "--version"), "C": version("gcc", "--version"),
                "Rust": version("rustc", "--version"), "Go": version("go", "version"),
                "Python": platform.python_version()}
    manifest = work / "build.json"
    if not a.reuse:
        work.mkdir(parents=True, exist_ok=True)
        if any(work.iterdir()):
            raise RuntimeError("choose an empty --work directory or use --reuse")
        for name, flags in BUILD.items():
            cmd = flags.copy()
            if cmd[0] == "sator":
                cmd[0] = a.sator
            cmd[cmd.index("-o") + 1] = work / name
            subprocess.run(cmd, cwd=HERE, env=env, check=True, timeout=300)
    files = ("kernels.sator", "kernels.c", "kernels.rs", "kernels.go", "oracle.py", "run.py")
    hashes = {"sources": {file: digest(HERE / file) for file in files},
              "executables": {name: digest(work / name) for name in BUILD},
              "sator_compiler": digest(a.sator)}
    record = {"versions": versions, "sha256": hashes}
    if a.reuse:
        if json.loads(manifest.read_text()) != record:
            raise RuntimeError("versions or digests changed, rebuild in an empty directory")
    else:
        manifest.write_text(json.dumps(record, indent=2) + "\n")
    return record


def worker_env(threads):
    count = str(threads)
    return {"ROTAS_THREADS": count, "OMP_NUM_THREADS": count, "GOMAXPROCS": count,
            "OMP_DYNAMIC": "FALSE"}


def run_group(a, work, case, threads, groups, steps, seed, order):
    checksum = expected(case, groups, steps, seed)
    answer = f"{checksum}\n".encode("ascii")
    env = {k: v for k, v in os.environ.items() if not k.startswith(("OMP_", "GOMP_"))}
    env.update(worker_env(threads))
    pin(a.cpus[:threads])
    times = {}
    for lang in order:
        cmd = [work / f"st-{case}"] if lang == "SATOR" else [work / lang.lower(), case]
        cmd.extend(map(str, (groups, steps, seed)))
        start = perf_counter_ns()
        proc = subprocess.run(cmd, env=env, capture_output=True, timeout=a.timeout)
        times[lang] = perf_counter_ns() - start
        if proc.returncode or proc.stderr or proc.stdout != answer:
            raise RuntimeError(
                f"{lang} {case} {groups} {steps} {seed} ({threads} threads) "
                f"expected {answer!r}, got {proc.stdout!r}, stderr {proc.stderr!r}, exit {proc.returncode}"
            )
    return {"seed": seed, "checksum": checksum, "order": order, "ns": times}


def validate(a, work):
    vectors = []
    for case in CASES:
        for groups, steps, seed in SMALL:
            for threads in THREADS:
                run_group(a, work, case, threads, groups, steps, seed, LANGUAGES)
            vectors.append({"case": case, "groups": groups, "steps": steps, "seed": seed,
                            "checksum": expected(case, groups, steps, seed)})
    return {"invocations": len(vectors) * len(THREADS) * len(LANGUAGES), "vectors": vectors}


def measure(a, work, case, threads):
    def rounds(count):
        return [run_group(a, work, case, threads, a.groups, a.steps,
                          SEEDS[i % len(SEEDS)], ORDERS[i % len(ORDERS)]) for i in range(count)]

    warmups = rounds(2)
    samples = rounds(12)
    summary = {}
    for lang in LANGUAGES:
        times = [s["ns"][lang] for s in samples]
        summary[lang] = {"median_ns": median(times), "min_ns": min(times), "max_ns": max(times)}
    values = [f"{lang} {s['median_ns'] / 1e6:.3f} ms" for lang, s in summary.items()]
    print(f"{case} {threads}T", *values, flush=True)
    return {"case": case, "threads": threads, "affinity": a.cpus[:threads],
            "summary": summary, "warmups": warmups, "samples": samples}


def main():
    a = arguments()
    initial = os.sched_getaffinity(0)
    config = {"cpus": a.cpus, "threads": THREADS, "groups": a.groups, "steps": a.steps,
              "seeds": SEEDS, "timeout_seconds": a.timeout, "reuse": a.reuse,
              "build": BUILD, "build_env": BUILD_ENV,
              "worker_env": {t: worker_env(t) for t in THREADS}}
    report = {"config": config, "host": host(a.cpus)}
    try:
        pin(a.cpus)
        with (nullcontext(a.work) if a.work else TemporaryDirectory()) as directory:
            work = Path(directory).resolve()
            report.update(prepare(a, work))
            report["checks"] = validate(a, work)
            # Fill the oracle cache before the first warmup.
            for case in CASES:
                for seed in SEEDS:
                    expected(case, a.groups, a.steps, seed)
            report["results"] = [measure(a, work, c, t) for c in CASES for t in THREADS]
    finally:
        os.sched_setaffinity(0, initial)
    a.out.parent.mkdir(parents=True, exist_ok=True)
    with a.out.open("x", encoding="utf-8") as dst:
        json.dump(report, dst, indent=1)
        dst.write("\n")


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as err:
        sys.exit(str(err))
