"""CUDA event benchmark of actual worker images generated from workers.sator."""
import argparse
import ctypes as c
import hashlib
import json
from pathlib import Path
import re
import statistics
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
N = 262147
BLOCK = 128
MASK = (1 << 64) - 1
SEEDS = (173, 123456789, 4294967295)
ROUNDS = (17, 129, 513)
REPEATS = 12
BATCH = 10
P, U, Q = c.c_void_p, c.c_uint, c.c_uint64
lib = c.CDLL("libcuda.so.1")


def call(name, *args):
    status = getattr(lib, "cu" + name)(*args)
    if status != 0:
        raise RuntimeError(f"{name} failed with code {status}")


def allocate(size):
    ptr = Q()
    call("MemAlloc_v2", c.byref(ptr), c.c_size_t(size))
    return ptr


def image(path, index):
    mod, func = P(), P()
    call("ModuleLoad", c.byref(mod), str(path).encode())
    call("ModuleGetFunction", c.byref(func), mod, f"st_worker_{index}".encode())
    regs, blocks = c.c_int(), c.c_int()
    call("FuncGetAttribute", c.byref(regs), 4, func)
    call("OccupancyMaxActiveBlocksPerMultiprocessor", c.byref(blocks), func, BLOCK, c.c_size_t(0))
    return func, {"registers": regs.value, "blocks_per_sm": blocks.value,
                  "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}


def measure(fn, dest, status, steps, seed, batch):
    begin, end, elapsed = P(), P(), c.c_float()
    for event in [begin, end]:
        call("EventCreate", c.byref(event), 0)
    count, rounds, salt = U(N), U(steps), U(seed)
    fields = (count, dest, status, rounds, salt)
    args = (P * len(fields))(*(c.addressof(x) for x in fields))
    call("EventRecord", begin, None)
    for _ in range(batch):
        call("LaunchKernel", fn, (N+BLOCK-1)//BLOCK, 1, 1, BLOCK, 1, 1, 0, None, args, None)
    call("EventRecord", end, None)
    call("EventSynchronize", end)
    call("EventElapsedTime", c.byref(elapsed), begin, end)
    for event in [begin, end]:
        call("EventDestroy_v2", event)
    return elapsed.value * 1000 / batch


def oracle(i, seed, steps, mix):
    x = (((i * 1664525 + seed) << 32) | ((i * 22695477 + 1) & 0xffffffff)) & MASK
    y = ((seed * 7 + i) << 32) | (((i ^ seed) * 2654435761) & 0xffffffff)
    if mix:
        for _ in range(steps):
            x ^= (x << 9) & MASK
        return x
    return (x + steps*y) & MASK


def control(opera, root):
    """Substitute only the addition in bench0. Check the register def-use chain."""
    text = subprocess.check_output([opera, "ptx", HERE/"workers.sator", "--entry",
                                    "bench0"], text=True)
    # Match the original wide operation only when packed directly from words
    # and immediately unpacked into two fresh words in the same basic block.
    pair = r"\{(%r\d+), (%r\d+)\}"
    region = re.compile(
        r"mov\.b64 (%d\d+), " + pair + r";\n  "
        r"mov\.b64 (%d\d+), " + pair + r";\n  "
        r"add\.u64 (%d\d+), \1, \4;\n  "
        r"mov\.b64 " + pair + r", \7;"
    )

    def replace(m):
        _, xl, xh, _, yl, yh, _, lo, hi = m.groups()
        return f"add.cc.u32 {lo}, {xl}, {yl};\n  addc.u32 {hi}, {xh}, {yh};"

    changed, count = region.subn(replace, text)
    if count != 1:
        raise RuntimeError("expected exactly one packed addition")
    # Assemble both kernels with identical flags.
    for index, code in enumerate((text, changed)):
        path = root/f"{index}.ptx"
        path.write_text(code)
        subprocess.run(["ptxas", "-O3", "--fmad=false",
                        "--allow-expensive-optimizations=true", "-arch=sm_75",
                        path, "-o", root/f"{index}.cubin"], check=True)


def run(root, carry):
    device, ctx, name = c.c_int(), P(), c.create_string_buffer(128)
    call("Init", 0)
    call("DeviceGet", c.byref(device), 0)
    call("DeviceGetName", name, len(name), device)
    call("CtxCreate_v2", c.byref(ctx), 0, device)
    try:
        which = (0, 0) if carry else range(4)
        fs, details = zip(*(image(root/f"{i}.cubin", j) for i, j in enumerate(which)))
        out = [allocate(N*8), allocate(N*8)]
        flag = allocate(4)
        call("MemsetD32_v2", flag, 0, c.c_size_t(1))
        report = {"device": name.value.decode(), "n": N, "block": BLOCK,
                  "batch": BATCH, "images": details, "measurements": []}
        cases = [("add_cc", 0)] if carry else [("add", 0), ("shift_xor", 2)]
        for case, offset in cases:
            for rounds in ROUNDS:
                wide, pairs, digests = [], [], []
                for j, seed in enumerate(SEEDS):
                    def launch(k, batch=BATCH):
                        return measure(fs[k+offset], out[k], flag, rounds, seed, batch)
                    for k in (0, 1):
                        launch(k, 3)
                    for t in range(REPEATS):
                        for k in ((0, 1) if (t+j)%2 == 0 else (1, 0)):
                            (wide, pairs)[k].append(launch(k))
                    actual = [(U*(2*N))(), (U*(2*N))()]
                    for k in (0, 1):
                        call("MemcpyDtoH_v2", actual[k], out[k], c.c_size_t(N*8))
                    if bytes(actual[0]) != bytes(actual[1]):
                        raise RuntimeError(f"output mismatch at {case}/{rounds}/{seed}")
                    for i in [0, 1, 63, 255, N//2, N-2, N-1]:
                        value = actual[0][i] | (actual[0][N+i] << 32)
                        if value != oracle(i, seed, rounds, offset):
                            raise RuntimeError(f"incorrect result at {case}/{rounds}/{seed}/{i}")
                    digests.append(hashlib.sha256(bytes(actual[0])).hexdigest())
                status = U()
                call("MemcpyDtoH_v2", c.byref(status), flag, c.c_size_t(4))
                if status.value:
                    raise RuntimeError("worker status indicates an error")
                a, b = statistics.median(wide), statistics.median(pairs)
                print(f"{case} {rounds} U64 {a:.3f} us vs pair {b:.3f} us, pair/U64 {b/a:.3f}")
                report["measurements"].append(dict(case=case, rounds=rounds,
                    seeds=SEEDS, hashes=digests, u64_us=wide, pair_us=pairs,
                    median_u64=a, median_pair=b))
        return report
    finally:
        call("CtxDestroy_v2", ctx)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--opera", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--carry", action="store_true",
                        help="compare bench0 with an explicit PTX carry pair")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        if args.carry:
            control(args.opera, root)
        else:
            for i in range(4):
                subprocess.run([args.opera, "cubin", HERE/"workers.sator", "--entry",
                                f"bench{i}", "-o", root/f"{i}.cubin"], check=True)
        data = run(root, args.carry)
        print(data["images"])
        with args.out.open("x") as stream:
            json.dump(data, stream, indent=1)
            stream.write("\n")


if __name__ == "__main__":
    main()
