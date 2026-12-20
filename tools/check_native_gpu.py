"""Load OPERA PTX with the NVIDIA driver and compare batched outputs, including the tail."""
import argparse
from contextlib import ExitStack
import ctypes as ct
from pathlib import Path
import subprocess
import tempfile

from check_native_devices import ADDER, TREE
from check_native_fp import bits
from check_native_kernels import integer_cases

W = ct.c_uint32
Q = ct.c_uint64
Pointer = ct.c_void_p


class CUDA:
    def __init__(self):
        self.lib = ct.CDLL("libcuda.so.1")
        self.call("cuInit", 0)
        device = ct.c_int()
        self.call("cuDeviceGet", ct.byref(device), 0)
        name = ct.create_string_buffer(256)
        self.call("cuDeviceGetName", name, len(name), device)
        print("NVIDIA device", name.value.decode(), flush=True)
        self.device = device
        self.context = Pointer()

    def call(self, name, *args):
        error = getattr(self.lib, name)(*args)
        if error:
            msg = ct.c_char_p()
            self.lib.cuGetErrorString(error, ct.byref(msg))
            raise RuntimeError(f"{name} failed with CUDA {error} {msg.value!r}")

    def batch(self, ptx, symbol, rows, word):
        # Structure-of-arrays layout, one extra block to exercise the guard.
        n = W(len(rows))
        inputs = [x for column in zip(*(args for args, _ in rows)) for x in column]
        data = (word * len(inputs))(*inputs)
        expected = [result for _, result in rows] + [0xdeadbeef] * 128
        output = (word * len(expected))(*([0xdeadbeef] * len(expected)))
        module, function = Pointer(), Pointer()
        with ExitStack() as stack:
            self.call("cuModuleLoadData", ct.byref(module), ct.c_char_p(ptx))
            stack.callback(self.call, "cuModuleUnload", module)
            self.call("cuModuleGetFunction", ct.byref(function), module, symbol.encode())
            src, dst = Q(), Q()
            for host, ptr in [(data, src), (output, dst)]:
                size = ct.c_size_t(ct.sizeof(host))
                self.call("cuMemAlloc_v2", ct.byref(ptr), size)
                stack.callback(self.call, "cuMemFree_v2", ptr)
                self.call("cuMemcpyHtoD_v2", ptr, host, size)
            args = (Pointer * 3)(ct.addressof(src), ct.addressof(dst), ct.addressof(n))
            self.call("cuLaunchKernel", function, 1+n.value//128, 1, 1, 128, 1, 1, 0, None, args, None)
            self.call("cuCtxSynchronize")
            self.call("cuMemcpyDtoH_v2", output, dst, ct.c_size_t(ct.sizeof(output)))
        for i, want in enumerate(expected):
            if output[i] != want:
                raise AssertionError((symbol, i, output[i], want))
        print(symbol, len(rows), "values and 128 guard words passed", flush=True)


def batches():
    ripple = [((x, y, c), x+y+c) for x in range(16) for y in range(16) for c in range(2)]
    tree = [((n, bits(1.0000000000000002)), bits(n*(n+1)*0.5)) for n in range(258)]
    yield ADDER, "ripple", ripple, W
    yield TREE, "main", tree, Q
    for source, entry, rows in integer_cases():
        # An intentional device trap invalidates the CUDA context.
        yield source, entry, [(args, x) for args, x in rows if x is not None], W


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("opera", type=Path)
    opts = cli.parse_args()
    device = CUDA()
    device.call("cuDevicePrimaryCtxRetain", ct.byref(device.context), device.device)
    try:
        device.call("cuCtxSetCurrent", device.context)
        with tempfile.TemporaryDirectory() as tmp:
            for index, (source, entry, rows, word) in enumerate(batches()):
                filename = Path(tmp)/f"{index}-{entry}.ptx"
                subprocess.run([opts.opera.resolve(), "ptx", source, "--entry", entry, "-O3",
                                "-o", filename], check=True, timeout=120)
                device.batch(filename.read_bytes(), "st_" + entry, rows, word)
    finally:
        device.call("cuDevicePrimaryCtxRelease_v2", device.device)


if __name__ == "__main__":
    main()
