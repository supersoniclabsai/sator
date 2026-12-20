"""Compare exported scalar objects against separately compiled LLVM references."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import re
import statistics
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SEEDS = (7, 123456789, 4294967295)
CASES = {
    "ripple": (ROOT/"examples/adder/ripple.sator", "ripple", 3),
    "linked": (ROOT/"examples/linked/main.sator", "main", 3),
    **{entry: (HERE/"methods.sator", entry, n) for entry, n in [
        ("curve", 4), ("luma", 3), ("morton", 2), ("saturate", 2), ("address", 3), ("distance", 4)
    ]},
}
ORDER = ["llvm", "O0", "O1", "O2", "O3"]


def run(*cmd):
    return subprocess.check_output(cmd, timeout=180)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def code_size(path):
    sections = run("objdump", "-h", path).decode()
    sizes = re.findall(r"^\s*\d+\s+(?:__text|\.text(?:\.\S+)?)\s+([a-fA-F0-9]+)", sections, re.M)
    if not sizes:
        raise RuntimeError(f"no text in {path}")
    return sum(int(x, 16) for x in sizes)


def build(tmp, name, opts):
    source, entry, arity = CASES[name]
    cc = os.environ.get("CC", "cc")
    caller = tmp / "caller.o"
    flags = ["-DBOOL_FLAG"] if name == "linked" else []
    run(cc, "-std=c11", "-Wall", "-Wextra", "-Werror", "-O3", "-c", HERE/"caller.c",
        "-DENTRY=st_" + entry, f"-DARITY={arity}", *flags, "-o", caller)
    executables, sizes = {}, {}
    for impl in ORDER:
        obj = tmp / (impl + ".o")
        if impl != "llvm":
            run(opts.opera, "obj", source, "--entry", entry, "--target", opts.target, "-" + impl, "-o", obj)
        elif opts.reference == "rustc":
            run("rustc", "--edition=2021", "--crate-type=lib", "--emit=obj", "--cfg", name,
                "-Copt-level=3", "-Cpanic=abort", "-Ctarget-cpu=" + opts.arch, HERE/"methods.rs", "-o", obj)
        else:
            cpu = "-march=x86-64" if opts.arch == "x86-64" else "-mcpu=" + opts.arch
            run("clang", "-std=c11", "-O3", cpu, "-D" + name, "-c", HERE/"methods.c", "-o", obj)
        binary = tmp / impl
        run(cc, caller, obj, "-o", binary)
        executables[impl] = binary
        sizes[impl] = {"text_bytes": code_size(obj), "file_bytes": obj.stat().st_size, "sha256": digest(obj)}
    return executables, sizes


def measure(tmp, name, opts):
    executables, sizes = build(tmp, name, opts)
    hashes = []
    for seed in SEEDS:
        expect = run(executables["llvm"], str(seed), "0")
        if len(expect) != 65536 * 4:
            raise AssertionError("short reference stream")
        hashes.append(hashlib.sha256(expect).hexdigest())
        for level in ORDER[1:]:
            got = run(executables[level], str(seed), "0")
            if expect != got:
                pos = next((i for i, (a, b) in enumerate(zip(got, expect)) if a != b), min(len(got), len(expect)))
                raise AssertionError(f"{name} {seed} {level} mismatch at word {pos//4}")
    samples = []
    for iteration in range(-2, opts.rounds):
        seed = SEEDS[iteration % len(SEEDS)]
        first = iteration % len(ORDER)
        schedule = ORDER[first:] + ORDER[:first]
        checks, times = set(), {}
        for impl in schedule:
            elapsed, check = map(int, run(executables[impl], str(seed), str(opts.calls)).split())
            checks.add(check)
            times[impl] = elapsed
        if len(checks) != 1:
            raise AssertionError((name, seed, iteration, checks))
        if iteration >= 0:
            samples.append(dict(seed=seed, order=schedule, checksum=checks.pop(), ns=times))
    medians = {k: statistics.median(row["ns"][k] for row in samples) / opts.calls for k in ORDER}
    ratio = medians["llvm"] / medians["O3"]
    print(f"{name:9s}  {medians['llvm']:6.3f}  {medians['O3']:6.3f}  {ratio:.3f}x  "
          f"{sizes['llvm']['text_bytes']:4}  {sizes['O3']['text_bytes']:4}", flush=True)
    return dict(objects=sizes, reference_outputs_sha256=hashes, median_ns_per_call=medians,
                llvm_over_O3=ratio, rounds=samples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("opera", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cpu", type=int, help="Linux CPU for affinity")
    parser.add_argument("--calls", type=int, default=4000000)
    parser.add_argument("--rounds", type=int, default=15)
    parser.add_argument("--reference", choices=("rustc", "clang"), default="rustc")
    args = parser.parse_args()
    args.opera = args.opera.resolve(strict=True)
    if args.out.exists() or not (0 < args.calls < 1 << 32) or args.rounds <= 0:
        parser.error("provide a new output path and positive calls and rounds")
    if args.cpu is not None:
        if not hasattr(os, "sched_setaffinity") or args.cpu not in os.sched_getaffinity(0):
            parser.error("choose an available Linux CPU")
        os.sched_setaffinity(0, {args.cpu})
    if (platform.system(), platform.machine()) == ("Darwin", "arm64"):
        args.target, args.arch = "macos-arm64", "apple-m1"
        info = subprocess.run(["sysctl", "-n", "machdep.cpu.brand_string"], capture_output=True, text=True)
        cpu = info.stdout.strip() if not info.returncode else "Apple Silicon (model unavailable)"
    elif (platform.system(), platform.machine()) == ("Linux", "x86_64"):
        args.target, args.arch = "linux-x64", "x86-64"
        cpu = next(line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                   if line.startswith("model name"))
    else:
        parser.error("requires Linux x86-64 or Apple Silicon")
    sources = {s for s, _, _ in CASES.values()} | set(HERE.glob("methods.*")) | {HERE/"caller.c", HERE/"run.py"}
    data = dict(target=args.target, cpu_model=cpu, pinned_cpu=args.cpu, target_cpu=args.arch,
                os=platform.platform(), compiler_sha256=digest(args.opera), reference=args.reference,
                reference_version=run(args.reference, "-vV" if args.reference == "rustc" else "--version").decode(),
                caller=run(os.environ.get("CC", "cc"), "--version").decode(),
                source_sha256={str(s.relative_to(ROOT)): digest(s) for s in sorted(sources)},
                calls=args.calls, warmups=2, seeds=SEEDS, checked_words_per_seed=65536, cases={})
    print("case         LLVM      O3   ratio  LLVM   O3")
    print("              ns/call              text bytes")
    for name in CASES:
        with tempfile.TemporaryDirectory() as folder:
            data["cases"][name] = measure(Path(folder), name, args)
    data["geomean_llvm_over_O3"] = statistics.geometric_mean(case["llvm_over_O3"] for case in data["cases"].values())
    with args.out.open("x") as output:
        json.dump(data, output, indent=2)
        output.write("\n")
    print("Geometric mean LLVM/O3", round(data["geomean_llvm_over_O3"], 3), flush=True)


if __name__ == "__main__":
    main()
