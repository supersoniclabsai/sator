"""Time equivalent U64 and low-first U32 GPU kernels. Requires CUDA and Python 3.10+."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import itertools
import json
import math
from pathlib import Path
import re
import statistics as stats
import subprocess
import tempfile

SOURCE = Path(__file__).with_name("kernels.cu")
GROUPS = {
    "add": ("add_u64", "add_pair", "add_cc_pair"),
    "mul": ("mul_u64", "mul_pair"),
    "mix": ("mix_u64", "mix_pair"),
    "copy": ("copy_u64", "copy_vector", "copy_neighbors", "copy_planes"),
}
NAMES = {name for variants in GROUPS.values() for name in variants}
SEEDS = (173, 123456789, 4294967295)
BLOCKS = (128, 256)


def command(*args):
    return subprocess.run(args, check=True, capture_output=False,
                          stdout=subprocess.PIPE, text=True, timeout=240).stdout


def instructions(text):
    """Keep live instructions through the final unconditional EXIT, excluding alignment."""
    result = {}
    parts = re.split(r"Function : (\w+)", text)
    for name, body in zip(parts[1::2], parts[2::2]):
        if name not in NAMES:
            continue
        if name in result:
            raise ValueError(f"multiple images for {name}")
        live = {}
        loops = []
        for address, op in re.findall(r"/\*([0-9a-fA-F]+)\*/\s*([^;\n]+?)\s*;", body):
            pc = int(address, 16)
            op = " ".join(op.split())
            live[pc] = op
            if op == "EXIT":
                break
            target = re.search(r"\bBRA\s+0x([a-fA-F0-9]+)", op)
            if target and (start := int(target.group(1), 16)) < pc:
                loops.append([s for p, s in live.items() if start <= p <= pc])
        if not live or list(live.values())[-1] != "EXIT":
            raise ValueError(f"unsupported disassembly of {name}")
        if len(loops) != (0 if name.startswith("copy_") else 1):
            raise ValueError(f"check the arithmetic loop in {name}")
        result[name] = {
            "static_count": len(live),
            "loop": loops[0] if loops else [],
            "memory": [s for s in live.values() if re.search(r"\b(LDG|STG)\.", s)],
        }
        if not result[name]["memory"]:
            raise ValueError(f"{name} has no global accesses")
    if set(result) != NAMES:
        raise ValueError(f"missing machine code for {sorted(NAMES-set(result))}")
    return result


def packed_ranges(numbers):
    return [round(x, 5) for x in (min(numbers), stats.median(numbers), max(numbers))]


def analyze(tsv, asm, flags, version, steps, length):
    cases, resources = {}, defaultdict(dict)
    gpu, preheat = {}, None
    if not tsv.endswith("verified\n"):
        raise ValueError("validation incomplete")
    for line in tsv.splitlines():
        tag, *row = line.split("\t")
        if tag == "gpu":
            gpu = {"name": row[0]}
            gpu.update(zip(("sm", "sms", "warp_size", "max_threads_per_sm",
                            "l2_bytes", "bus_bits", "driver", "runtime"),
                           map(int, row[1:]), strict=True))
        elif tag == "preheat":
            preheat = int(row[0])
        elif tag == "resources":
            name = row[0]
            block, blocks, regs, local, shared = map(int, row[1:])
            resources[name][str(block)] = {
                "active_blocks_per_sm": blocks,
                "max_occupancy": blocks * block / gpu["max_threads_per_sm"],
                "registers_per_thread": regs, "local_bytes": local, "shared_bytes": shared}
        elif tag == "case":
            name = row[0]
            block, n, repeat_steps, offset, seed, batch, warm = map(int, row[1:-1])
            order, times = zip(*(pair.split(":") for pair in row[-1].split(",")), strict=True)
            times = list(map(float, times))
            if not all(math.isfinite(v) and v > 0 for v in times):
                raise ValueError(f"invalid timing {name}")
            if (name, block, offset, seed) in cases:
                raise ValueError("duplicate trial")
            cases[name, block, offset, seed] = (
                n, repeat_steps, batch, warm, list(map(int, order)), times)
        elif tag != "verified":
            raise ValueError(tag)
    if not gpu or set(resources) != NAMES or not preheat:
        raise ValueError("missing device metadata")
    if f"-arch=sm_{gpu['sm']}" not in flags:
        raise ValueError("specify the device's native --arch so SASS matches the launch")
    groups = []
    ratios = defaultdict(list)
    for op, variants in GROUPS.items():
        offsets = (0, 8) if op == "copy" else (0,)
        for delta in offsets:
            for block in BLOCKS:
                trials = []
                samples = defaultdict(list)
                paired = defaultdict(list)
                for seed in SEEDS:
                    raw = [cases.pop((name, block, delta, seed)) for name in variants]
                    params = {(n, it, batch, warm) for n, it, batch, warm, _, _ in raw}
                    if len(params) != 1:
                        raise ValueError("different launch shapes within a comparison")
                    n, it, batch, warm = params.pop()
                    if (n, it) != ((length, 0) if op == "copy" else (262147, steps)):
                        raise ValueError("unexpected work count")
                    orders = list(zip(*(r[4] for r in raw), strict=True))
                    counts = Counter(orders)
                    if set(counts) != set(itertools.permutations(range(len(raw)))) or len(set(counts.values())) != 1:
                        raise ValueError("unbalanced launch order")
                    timings = {}
                    seed_ratios = {}
                    for idx, (name, record) in enumerate(zip(variants, raw)):
                        data = record[5]
                        if len(data) != len(orders):
                            raise ValueError("missing sample")
                        timings[name] = data
                        samples[name].extend(data)
                        if idx:
                            pairs = [t / base for t, base in zip(data, raw[0][5])]
                            paired[name].extend(pairs)
                            seed_ratios[name] = round(stats.median(pairs), 5)
                            ratios[name, delta].append(pairs)
                    trials.append(dict(seed=seed, positions=orders, us=timings,
                                       paired_median_ratios=seed_ratios))
                summary = {}
                for name in variants:
                    sample = samples[name]
                    record = {"min_median_max_us": packed_ranges(sample)}
                    if op == "copy":
                        record["effective_GB_s"] = round(16*n / (1000 * stats.median(sample)), 3)
                    if name != variants[0]:
                        record["ratio_to_u64"] = packed_ranges(paired[name])
                    summary[name] = record
                groups.append(dict(op=op, block=block, offset_bytes=delta, elements=n,
                                   steps=it, launches_per_batch=batch, warmups=warm,
                                   variants=variants, summary=summary, trials=trials))
    if cases:
        raise ValueError("unexpected trials")
    comparisons = []
    for (name, delta), sets in ratios.items():
        ratio = stats.median(itertools.chain.from_iterable(sets))
        medians = list(map(stats.median, sets))
        winner = None
        if min(medians) > 1 and ratio >= 1.05:
            winner = "u64"
        elif max(medians) < 1 and ratio <= 0.95:
            winner = name
        comparisons.append(dict(variant=name, offset_bytes=delta, median_ratio=round(ratio, 5),
                                seed_block_ratio_range=packed_ranges(medians), winner=winner))
        print(f"{name:<16} +{delta} bytes vs U64 {ratio:.3f}x, lead {winner or 'inconclusive'}")
    return dict(device=gpu, flags=flags, nvcc=version,
                kernels_sha256=sha256(SOURCE.read_bytes()).hexdigest(),
                preheat_launches=preheat, resources=resources, sass=asm,
                comparisons=comparisons, measurements=groups)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arch", default="sm_75")
    parser.add_argument("--steps", type=int, default=513)
    parser.add_argument("--length", type=int, default=1 << 22)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if args.out.exists():
        parser.error("choose a new result file")
    if not re.fullmatch(r"sm_\d{2,3}", args.arch):
        parser.error("choose a native SM such as sm_75")
    if not 1 <= args.steps <= 1023 or not args.steps % 2:
        parser.error("--steps must be odd and between 1 and 1023")
    if not 262147 <= args.length <= 1 << 24 or args.length % 64:
        parser.error("--length must be a multiple of 64 between 262147 and 16777216")
    flags = ["-std=c++17", "-O3", f"-arch={args.arch}", "--fmad=false"]
    version = command("nvcc", "--version").splitlines()[-2].strip()
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp, "comparison")
        subprocess.run(["nvcc", *flags, SOURCE, "-o", exe], check=True, timeout=240)
        asm = instructions(command("cuobjdump", "--dump-sass", exe))
        measurements = command(exe, str(args.steps), str(args.length))
    result = analyze(measurements, asm, flags, version, args.steps, args.length)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open("x") as output:
        json.dump(result, output, indent=1)
        output.write("\n")


if __name__ == "__main__":
    main()
