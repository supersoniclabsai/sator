"""Compare OPERA ELF leaves with independently written Rust compiled by LLVM."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
from statistics import geometric_mean, median
from subprocess import check_output
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CASES = {
    "ripple": (3, ROOT / "examples/adder/ripple.sator"),
    "main": (3, ROOT / "examples/linked/main.sator"),
    **{name: (n, HERE / "methods.sator") for name, n in
       [("curve", 1), ("luma", 1), ("morton", 2), ("saturate", 2), ("address", 3), ("distance", 3)]},
}
FLAGS = ["--crate-type=lib", "--emit=obj", "--edition=2021", "-Copt-level=3",
         "-Ctarget-cpu=x86-64", "-Ccodegen-units=1", "-Coverflow-checks=no", "-Cpanic=abort"]
LEVELS = ["O0", "O1", "O2", "O3", "LLVM"]
SEEDS = [7, 123456789, 4294967295]


def call(*args):
    return check_output(args, timeout=90)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def harness():
    """A single compiled caller, direct calls, external symbols and no LTO."""
    prototypes, loops = [], []
    for i, (name, (arity, _)) in enumerate(CASES.items()):
        prototypes.append(f"extern uint32_t st_{name}({','.join(['uint32_t']*arity)});")
        args = ["a", "b", "(i >> 8) & 1" if name == "ripple" else
                "i & 1" if name == "main" else "(i * 137 + seed) & 16777215"]
        loops.append(f"""
    case {i}:
        for (uint32_t i = 0; i < count; i++) {{
            uint32_t a = i + seed, b = (i * 37u) ^ (seed >> 8);
            if (check && i < 512) {{ a = i & 15; b = (i >> 4) & 15; }}
            uint32_t v = st_{name}({', '.join(args[:arity])});
            if (check) fwrite(&v, 4, 1, stdout);
            sum += v;
        }}
        break;""")
    return """
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>
""" + "\n".join(prototypes) + """
static uint64_t timer(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t)) exit(2);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}
int main(int argc, char **argv) {
    if (argc != 5) return 2;
    uint32_t seed = strtoul(argv[2], NULL, 10);
    uint32_t count = strtoul(argv[3], NULL, 10);
    int check = atoi(argv[4]);
    uint32_t sum = 0;
    int which = atoi(argv[1]);
    uint64_t start = timer();
    switch (which) {
""" + "".join(loops) + r"""
    default: return 2;
    }
    uint64_t elapsed = timer() - start;
    if (!check) printf("%u %llu\n", sum, (unsigned long long)elapsed);
    return 0;
}
"""


def sizes(objects):
    result = {}
    for obj in objects:
        for row in call("nm", "-S", "--defined-only", obj).decode().splitlines():
            parts = row.split()
            if len(parts) == 4 and parts[3].startswith("st_"):
                result[parts[3][3:]] = int(parts[1], 16)
    if result.keys() != CASES.keys():
        raise SystemExit(f"missing object symbol in {objects}")
    return result


def build(work, opera):
    caller = work / "caller.c"
    caller.write_text(harness(), encoding="ascii")
    common = work / "caller.o"
    call("cc", "-O3", "-march=x86-64", "-std=c11", "-c", caller, "-o", common)
    sizes_by_level = {}
    for tool in LEVELS:
        if tool == "LLVM":
            obj = work / "llvm.o"
            call("rustc", *FLAGS, HERE / "methods.rs", "-o", obj)
            objects = [obj]
        else:
            objects = []
            for name, (_, source) in CASES.items():
                obj = work / f"{tool}-{name}.o"
                call(opera, "obj", source, "--entry", name, "-" + tool, "-o", obj)
                objects.append(obj)
        sizes_by_level[tool] = sizes(objects)
        call("cc", common, *objects, "-o", work / tool)
    return sizes_by_level, digest(common)


def benchmark(args, tmp):
    binary_sizes, driver_hash = build(tmp, args.opera)
    os.sched_setaffinity(0, {args.cpu})
    cpu = next(line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
               if line.startswith("model name"))
    results = {"cpu": cpu, "logical_cpu": args.cpu, "kernel": platform.release(),
               "compiler_sha256": digest(args.opera), "driver_sha256": driver_hash,
               "cc": call("cc", "--version").decode().splitlines()[0],
               "rustc": call("rustc", "-vV").decode().strip(), "rust_flags": FLAGS,
               "sources": {str(f.relative_to(ROOT)): digest(f) for f in
                           sorted({src for _, src in CASES.values()} | {HERE / "methods.rs", HERE / "run.py"})},
               "bytes": binary_sizes, "rounds": args.rounds, "warmups": 2, "count": args.count,
               "seeds": SEEDS, "levels": LEVELS, "cases": {}}
    ratios = []
    for i, case in enumerate(CASES):
        for seed in SEEDS:
            data = [call(tmp / t, str(i), str(seed), "65536", "1") for t in LEVELS]
            if any(len(v) != 65536*4 or v != data[-1] for v in data):
                raise SystemExit(f"differential check failed on {case} seed {seed}")
        times = {t: [] for t in LEVELS}
        sums = []
        for j in range(-2, args.rounds):
            seed = SEEDS[j % len(SEEDS)]
            start = (i + j) % len(LEVELS)
            checks = set()
            for tool in LEVELS[start:] + LEVELS[:start]:
                output = call(tmp / tool, str(i), str(seed), str(args.count), "0")
                value, elapsed = map(int, output.split())
                checks.add(value)
                if j >= 0:
                    times[tool].append(elapsed)
            if len(checks) != 1:
                raise SystemExit(f"timed checksum mismatch on {case} seed {seed}")
            if j >= 0:
                sums.append(checks.pop())
        medians = {tool: median(ns)/args.count for tool, ns in times.items()}
        ratio = medians["LLVM"] / medians["O3"]
        ratios.append(ratio)
        print(f"{case:10s}  " + "  ".join(f"{t} {v:7.3f}" for t, v in medians.items()) +
              f" ns/call  LLVM/O3 {ratio:.3f}", flush=True)
        results["cases"][case] = {"elapsed_ns": times, "sums": sums, "median_ns_per_call": medians}
    print(f"Geometric mean LLVM/O3 {geometric_mean(ratios):.3f}, O3 faster on {sum(r>1 for r in ratios)}/{len(ratios)}")
    with args.out.open("x") as out:
        json.dump(results, out, indent=2)
        out.write("\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("opera", type=Path, help="native self-compiled OPERA")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--count", type=int, default=4000000)
    parser.add_argument("--rounds", type=int, default=15)
    args = parser.parse_args()
    if args.cpu not in os.sched_getaffinity(0) or not 0 < args.count < 2**32 or args.rounds <= 0:
        parser.error("need an available CPU, positive round count and a positive U32 iteration count")
    args.opera = args.opera.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="opera-llvm-") as folder:
        benchmark(args, Path(folder))
