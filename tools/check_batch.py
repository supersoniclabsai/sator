"""Validate scalar CUDA standalone binaries and host ABI on a real device."""
import argparse
import ctypes as C
import os
from pathlib import Path
import subprocess as sp
import tempfile

ADDER = Path(__file__).resolve().parents[1] / "examples" / "adder"
U32 = C.c_uint32
WORDS = C.POINTER(U32)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--arch", default="sm_75")
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--verified", action="store_true")
    args = parser.parse_args()
    compiler = args.compiler.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="sator-batch-") as td:
        root = Path(td)
        for case, name, source, columns, expected in (
            ("ripple", "ripple", (ADDER / "ripple.sator").read_text(encoding="utf8"),
             [[i & 15 for i in range(512)], [i >> 4 & 15 for i in range(512)],
              [i >> 8 for i in range(512)]],
             [(i & 15) + (i >> 4 & 15) + (i >> 8) for i in range(512)]),
            ("gate", "equal", "def equal(x:Bool,y:Bool):Bool\n  x == y\nend\n",
             [[i & 1 for i in range(129)], [0]*129], [1 - (i & 1) for i in range(129)]),
            ("zero", "main", "def main():U32\n  4294967295\nend\n", [], [4294967295]),
        ):
            path = root / case
            path.mkdir()
            law = ""
            if args.verified and case == "ripple":
                (path / "spec.sator").write_bytes((ADDER / "spec.sator").read_bytes())
                law = '  contract "spec.sator"\n  verify\n'
            (path / "program.sator").write_text(source, encoding="utf8")
            (path / "sator.sator").write_text(
                f'build do\n  name "test"\n  source "program"\n  entry :{name}\n'
                f'  target :cuda\n  gpu :{args.arch}\n{law}'
                '  emit :binary, :object, :library, :header, :rust, :ptx, :cubin\nend\n',
                encoding="utf8")
            sp.run([compiler, "build"], cwd=path, check=True, timeout=300, stdout=sp.DEVNULL)
            base = path / "build" / "test"
            win = os.name == "nt"
            lib = base.with_suffix(".dll" if win else ".so")
            exe = base.with_suffix(".exe" if win else "")
            image = base.with_suffix(".cubin").read_bytes()
            obj = base.with_suffix(".obj" if win else ".o")
            assert all(image in p.read_bytes() for p in (lib, exe, obj))
            symbol = "st_batch_" + name
            for ext in [".h", ".rs"]:
                assert symbol in base.with_suffix(ext).read_text()
            for p in [*path.glob("*.sator"), base.with_suffix(".cubin"), base.with_suffix(".ptx")]:
                p.unlink()
            cmd = [exe, *[",".join(map(str, col)) for col in columns]]
            out = "".join(f"{v}\n" for v in expected).encode("ascii")
            assert sp.check_output(cmd, timeout=30) == out
            if args.sanitize:
                log = path / "memcheck.log"
                report = sp.check_output(["compute-sanitizer", "--error-exitcode=9",
                                          "--log-file", log, "--tool", "memcheck", *cmd], timeout=90)
                assert report == out and "0 errors" in log.read_text()
            if columns:
                for bad in ["", "-1", "+1", "4294967296", "2,,4", "1,", "1", ",1"]:
                    run = sp.run([exe, bad, *cmd[2:]], capture_output=True, timeout=15)
                    assert run.returncode and not run.stdout
            # Load in a child process on Windows so the DLL is unloaded before cleanup.
            check_call(lib, symbol, columns, expected, case)
            print(case, len(expected), "results, embedded image, bad inputs and ABI passed", flush=True)


def check_call(lib, symbol, columns, expected, case):
    if os.name == "nt":
        import multiprocessing as mp
        child = mp.Process(target=use_library, args=(lib, symbol, columns, expected, case))
        child.start()
        child.join(60)
        if child.is_alive():
            child.terminate()
            child.join()
        assert child.exitcode == 0
    else:
        use_library(lib, symbol, columns, expected, case)


def use_library(lib, symbol, columns, expected, case):
    f = getattr(C.CDLL(str(lib)), symbol)
    f.argtypes, f.restype = [WORDS, C.c_size_t, WORDS, C.c_size_t], C.c_int
    n = len(expected)
    flat = [x for column in columns for x in column]
    inputs = (U32 * len(flat))(*flat) if flat else None
    result = (U32 * n)()
    assert f(None, 0, None, 0) == 0
    assert f(inputs, len(flat), result, n) == 0
    assert list(result) == expected
    before = bytes(result)
    assert f(inputs, len(flat)+1, result, n) == -1
    assert f(None, 0, result, 2**32) == -1
    if columns:
        assert f(inputs, len(flat), inputs, n) == -2
        assert f(None, len(flat), result, n) == -1
    if case == "gate":
        inputs[len(flat)-1] = 2
        assert f(inputs, len(flat), result, n) == -1
    assert bytes(result) == before


if __name__ == "__main__":
    main()
