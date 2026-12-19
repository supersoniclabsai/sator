"""Run OPERA in Lean and publish only TENET-checked Wasm, Linux ELF, Verilog or PTX."""
import argparse
from contextlib import ExitStack
import os
from pathlib import Path
import re
import tempfile

from verify import hardware, require_scalar_wasm, require_universal, verifier


def publish_targets(directory, files):
    # Reserve a new directory exclusively. Undo only files created here if
    # a local write fails after the joint verdict.
    with ExitStack() as rollback:
        directory.mkdir(mode=0o700)
        rollback.callback(directory.rmdir)
        for name, data in files.items():
            path = directory / name
            with path.open("xb") as output:
                rollback.callback(path.unlink)
                output.write(data)
                if name == "app.elf" and os.name == "posix":
                    output.flush()
                    os.fchmod(output.fileno(), 0o700)
        rollback.pop_all()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--entry", default="main")
    parser.add_argument("--contract", type=Path, action="append", default=[])
    target = parser.add_mutually_exclusive_group()
    parser.add_argument("--binary64", action="store_true", help="binary64 Wasm, ELF, PTX or Verilog with --result or --all-inputs")
    parser.add_argument("--reference", type=Path, help="match an independent two-argument F64 kernel for all inputs")
    parser.add_argument("--all-inputs", action="store_true", help="require a universal F64 arithmetic translation")
    target.add_argument("--kernel", action="store_true", help="compile an OPERA bootstrap kernel to Wasm")
    seed = parser.add_mutually_exclusive_group()
    seed.add_argument("--from-source", action="store_true",
                      help="build the portable compiler and all four targets from SATOR sources alone")
    seed.add_argument("--unified-wasm", help="reproduce application Wasm and any selected target with one OPERA compiler")
    seed.add_argument("--compiler-wasm", help="rebuild the OPERA stages or kernel with a reviewed Wasm seed")
    parser.add_argument("--replay", nargs=2, metavar=("INPUT", "OUTPUT"), help="require a matching kernel invocation")
    target.add_argument("--all-targets", action="store_true",
                        help="write checked Wasm, ELF, PTX and Verilog to a new directory")
    target.add_argument("--elf", action="store_true", help="emit a Linux x86-64 executable")
    target.add_argument("--verilog", action="store_true", help="emit combinational scalar or sequential binary64 RTL")
    target.add_argument("--ptx", action="store_true", help="emit a PTX batch kernel")
    parser.add_argument("--result")
    parser.add_argument("--arg", action="append", default=[])
    parser.add_argument("-o", required=True, type=Path, dest="output")
    args = parser.parse_args()
    if args.reference is not None and not (args.all_inputs and args.all_targets):
        parser.error("--reference requires --all-inputs and --all-targets")
    if args.from_source and not args.all_targets:
        parser.error("--from-source requires --all-targets")
    if args.all_targets and not (args.unified_wasm or args.from_source):
        parser.error("--all-targets requires --unified-wasm or --from-source")
    if args.kernel and (args.binary64 or args.contract):
        parser.error("--kernel excludes --binary64 and contracts")
    if args.replay and not args.kernel:
        parser.error("--replay requires --kernel")
    if args.output.exists() or args.output.is_symlink():
        parser.error("output already exists")
    if args.all_inputs and (not args.binary64 or args.arg or args.result is not None):
        parser.error("--all-inputs requires --binary64 without observations")
    if args.binary64 != (args.result is not None or args.all_inputs) or (args.arg and not args.binary64):
        parser.error("provide --result and any --arg values only with --binary64, which requires --result")
    if len(args.contract) >= 64:
        parser.error("expected at most 63 contracts")
    mode = next((m for m in ("kernel", "elf", "verilog", "ptx", "binary64") if getattr(args, m)), "linked")
    device = None
    if args.binary64 and mode != "binary64":
        device = mode
        mode = "rtl64" if args.verilog else mode + "64"
    observation = (args.result, args.arg) if args.result is not None else None
    with tempfile.TemporaryDirectory(prefix="opera-") as tmp:
        # Both readers see identical bytes even if the original path changes.
        paths = []
        inputs = [args.source, *args.contract]
        if args.reference is not None:
            inputs.append(args.reference)
        for i, source in enumerate(inputs):
            if source.suffix != ".sator" or source.is_symlink() or not source.is_file():
                parser.error(f"expected a regular .sator file at {source}")
            snapshot = Path(tmp, f"input-{i}.sator")
            with source.open("rb") as f:
                text = f.read(131073)
            if len(text) > 131072:
                parser.error(f"{source} exceeds 131072 bytes")
            snapshot.write_bytes(text)
            paths.append(snapshot)
        reference = paths.pop() if args.reference is not None else None
        program, *contracts = paths
        if args.all_targets:
            compiler = None
            if not args.from_source:
                seed = Path(args.unified_wasm)
                if seed.is_symlink() or not seed.is_file():
                    parser.error("expected a regular portable compiler file")
                with seed.open("rb") as f:
                    data = f.read(1048577)
                if len(data) > 1048576:
                    parser.error("portable compiler exceeds 1048576 bytes")
                compiler = Path(tmp, "portable.wasm")
                compiler.write_bytes(data)
            with verifier(portable=args.binary64, portable_scalar=not args.binary64, emit=True) as build:
                verdict, files = build(program, args.entry, compiler, contracts, observation, reference)
            try:
                publish_targets(args.output, files)
            except OSError as error:
                raise SystemExit(str(error)) from error
            print(verdict, end="")
            extra = " and portable.wasm" if args.from_source else ""
            print(f"OPERA wrote four checked targets{extra} in {args.output}")
            return
        with verifier(pipeline=True) as compile_source:
            data = compile_source(program, args.entry, mode, contracts,
                                  compiler_wasm=None if args.kernel else args.compiler_wasm,
                                  unified_wasm=args.unified_wasm)
        scalar_pair = args.unified_wasm is not None and mode in ("elf", "verilog", "ptx")
        if device or scalar_pair:
            data, wasm = data
            if device == "verilog":
                data += hardware()
            intermediate = Path(tmp, "intermediate.wasm")
            intermediate.write_bytes(wasm)
        candidate = Path(tmp, "candidate.bin")
        candidate.write_bytes(data)
        with verifier(binary64=args.binary64, kernel=args.kernel) as check:
            if args.kernel:
                result = check(None, args.entry, [program], [], wasm=candidate, replay=args.replay,
                               compiler_wasm=args.compiler_wasm)
                kind = "kernel-replay" if args.replay else "kernel-wasm"
                if args.compiler_wasm is not None:
                    kind += "-compiled"
            elif args.all_inputs:
                files = {device: candidate} if device else {}
                result = check(None, args.entry, [program], contracts, wasm=intermediate if device else candidate,
                               all_inputs=True, **files)
                kind = "binary64-all-inputs" + ("-" + device if device else "")
            elif device:
                result = check(None, args.entry, [program], contracts, observation,
                               wasm=intermediate, **{device: candidate})
                kind = "direct-binary64-" + device
            elif mode in ("elf", "verilog", "ptx"):
                if scalar_pair:
                    require_scalar_wasm(check(None, args.entry, [program], contracts, wasm=intermediate))
                result = check(None, args.entry, [program], contracts, **{mode: candidate})
                kind = "direct-" + mode
            else:
                result = check(None, args.entry, [program], contracts, observation, wasm=candidate)
                kind = "direct-binary64-wasm" if args.binary64 else "direct-wasm"
        if args.all_inputs:
            require_universal(result, kind, contracts)
        elif result.returncode or not re.fullmatch(rf"TENET_ACCEPT {kind} [0-9]+\n", result.stdout):
            raise SystemExit(result.stdout or "missing TENET verdict")
    try:
        with args.output.open("xb") as output:
            output.write(data)
            if args.elf and os.name == "posix":
                output.flush()
                os.fchmod(output.fileno(), 0o700)
    except OSError as error:
        raise SystemExit(str(error)) from error
    if args.compiler_wasm is not None and not args.kernel:
        print("Lean replay reproduced the compiler and all selected OPERA stages")
    if args.unified_wasm is not None:
        print("Lean replay reproduced the unified compiler and the application Wasm")
        if device:
            print("Lean replay reproduced the binary64 writer")
        if scalar_pair:
            print("Lean replay reproduced the scalar writer from the same MIR")
    print(result.stdout, end="")
    print(f"OPERA wrote {args.output} ({len(data)} bytes)")


if __name__ == "__main__":
    main()
