"""Run the independent Lean checker from a reviewed checkout, without Rust."""
import argparse
from contextlib import contextmanager
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def require_scalar_wasm(result):
    if result.returncode or not re.fullmatch(r"TENET_ACCEPT direct-wasm [0-9]+\n", result.stdout):
        raise SystemExit(result.stdout or "missing scalar Wasm verdict")


def require_universal(result, kind, contracts):
    match = re.fullmatch(rf"TENET_ACCEPT {kind} (0|[1-9][0-9]{{0,2}})\n", result.stdout)
    if result.returncode or not match:
        raise SystemExit(result.stdout or "missing universal binary64 verdict")
    count = int(match[1])
    if (not contracts and count != 0) or (contracts and not len(contracts) <= count < 256):
        raise SystemExit("unexpected universal binary64 law count")


def require_portable(result, binary64, all_inputs, contracts, reference=None):
    kind = "binary64-all-inputs" if all_inputs else "binary64" if binary64 else "scalar"
    if reference is not None:
        kind = "binary64-reference"
    if all_inputs and contracts:
        kind = "binary64-reference-laws" if reference is not None else "binary64-laws"
    if all_inputs:
        return require_universal(result, "portable-" + kind, contracts)
    count = "[1-9][0-9]*" if contracts else "(?:0|[1-9][0-9]*)"
    if result.returncode or not re.fullmatch(rf"TENET_ACCEPT portable-{kind} {count}\n", result.stdout):
        raise SystemExit(result.stdout or "missing joint portable verdict")


def hardware():
    return (ROOT / "opera/fpu64.v").read_bytes() + (ROOT / "opera/rtl64.v").read_bytes()


@contextmanager
def verifier(
    *,
    bootstrap=False,
    binary64=False,
    kernel=False,
    seed=False,
    pipeline=False,
    portable=False,
    portable_scalar=False,
    emit=False,
    tensor=False,
):
    if sum((bootstrap, binary64, kernel, seed, pipeline, portable, portable_scalar, tensor)) > 1:
        raise ValueError("choose only one verifier model")
    if emit and not (portable or portable_scalar):
        raise ValueError("portable emission requires a joint verifier")
    lean = os.environ.get("SATOR_LEAN", "lean")
    if os.path.dirname(lean):
        lean = str(Path(lean).resolve(strict=True))
    with tempfile.TemporaryDirectory(prefix="tenet-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp,
                   ELAN_TOOLCHAIN=(ROOT / "lean-toolchain").read_text().strip())
        opts = dict(cwd=tmp, env=env, text=True, encoding="utf8",
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

        def run(*args):
            return subprocess.run([lean, *args], **opts)

        version = run("--version")
        if version.returncode or not version.stdout.startswith("Lean (version 4.36.0,"):
            raise SystemExit("expected Lean 4.36.0")

        # Assemble only the transitive imports of the reviewed model. Never
        # open a module from the project, current directory or evidence.
        modules = ["import Std\n"]
        seen = {"Std"}

        def visit(name):
            if name in seen:
                return
            seen.add(name)
            source = (ROOT / "proof" / (name + ".lean")).read_text(encoding="utf8")
            for dep in re.findall(r"^import (\w+)", source, re.M):
                visit(dep)
            modules.append(re.sub(r"^(import |#print ).*$", "", source, flags=re.M))

        if emit:
            visit("OperaCandidate")
            visit("OperaSourceBuild")
        if portable_scalar:
            visit("ScalarReplay")
            visit("OperaFiles")
            visit("OperaScalarReview")
            driver = ROOT / "verifier/PortableScalarMain.lean"
        elif portable:
            visit("FloatShift")
            visit("OperaFiles")
            visit("OperaSlotReference")
            visit("OperaCallReview")
            driver = ROOT / "verifier/PortableMain.lean"
        elif pipeline:
            visit("OperaFiles")
            visit("OperaPortable")
            driver = ROOT / "verifier/CompileMain.lean"
        elif seed:
            visit("KernelSeed")
            driver = ROOT / "verifier/SeedMain.lean"
        elif kernel:
            visit("KernelCompiler")
            visit("KernelLinearBytes")
            driver = ROOT / "verifier/KernelMain.lean"
        elif tensor:
            visit("TensorPortable")
            driver = ROOT / "verifier/TensorMain.lean"
        elif binary64:
            visit("FloatShift")
            visit("FloatLawTarget")
            driver = ROOT / "verifier/FloatMain.lean"
        else:
            visit("ScalarReplay")
            driver = ROOT / "verifier/Main.lean"
        # Compile and run the same reviewed inputs even if the checkout changes
        # while Lean is building Verdict or between calls on this verifier.
        def snapshot(path):
            private = Path(tmp, path.name)
            private.write_bytes(path.read_bytes())
            return private

        driver = snapshot(driver)
        if emit:
            emitter = snapshot(ROOT / "verifier/PortableEmit.lean")
        Path(tmp, "Verdict.lean").write_text("\n".join(modules), encoding="utf8")
        flags = ["-M4096", "-DwarningAsError=true"]
        build = run(*flags, "-o", "Verdict.olean", "Verdict.lean")
        if build.returncode or build.stdout:
            raise SystemExit(build.stdout or "verifier build failed")

        def verify(bundle, entry, sources, contracts, observation=None, *,
                   wasm=None, elf=None, verilog=None, ptx=None, self_host=False, replay=None,
                   compiler_wasm=None, unified_wasm=None, all_inputs=False):
            files = [(k, f) for k, f in (("elf", elf), ("verilog", verilog), ("ptx", ptx)) if f is not None]
            if all_inputs and (not binary64 or not wasm or observation is not None
                               or bundle is not None or (contracts and len(sources) != 1)):
                raise ValueError("all-input review requires binary64 Wasm and one source for exact contracts")
            device64 = binary64 and bool(files)
            if device64:
                if len(files) != 1 or bundle is not None or (observation is None and not all_inputs) or self_host:
                    raise ValueError("binary64 device review requires a direct observation or supported all-input review")
            elif files and (len(files) != 1 or kernel or tensor or binary64 or bundle is not None
                            or (wasm is not None and unified_wasm is None)
                            or observation is not None or self_host):
                raise ValueError("standalone artifact requires only scalar sources, contracts and an entry")
            if replay is not None and (not kernel or self_host or len(replay) != 2):
                raise ValueError("replay requires a kernel input and output")
            if self_host and (not kernel or len(sources) != 1 or entry != "compile"):
                raise ValueError("self-host review requires one compiler source and the compile entry")
            if kernel and (binary64 or contracts or bundle is not None or observation is not None or wasm is None):
                raise ValueError("kernel review requires only sources, entry and Wasm")
            paths = [str(Path(p).absolute()) for p in [*sources, *contracts]]
            if unified_wasm is not None:
                if (bundle is not None or len(sources) != 1 or len(contracts) >= 64 or tensor
                        or compiler_wasm is not None or self_host or wasm is None):
                    raise ValueError("unified review requires one source and direct application Wasm")
                mode = "kernel" if kernel else "binary64" if binary64 else "linked"
                device = None
                if files:
                    kind, device = files[0]
                    mode = ("rtl64" if kind == "verilog" else kind + "64") if binary64 else kind
                with verifier(pipeline=True) as compile_source:
                    pinned, module = compile_source(paths[0], entry, mode, paths[1:],
                                                    unified_wasm=unified_wasm, review_wasm=wasm,
                                                    review_device=device)
                    target = {kind: module.with_name("target.bin")} if files else {}
                    if files and not binary64:
                        web = verify(None, entry, pinned[:1], pinned[1:], wasm=module)
                        require_scalar_wasm(web)
                        return verify(None, entry, pinned[:1], pinned[1:], **target)
                    return verify(None, entry, pinned[:1], pinned[1:], observation, wasm=module,
                                  replay=replay, all_inputs=all_inputs, **target)
            if tensor:
                if bundle is not None or contracts or observation is not None or wasm is None:
                    raise ValueError("expected tensor sources and a standalone Wasm file")
                return run(*flags, "--run", driver, entry, str(Path(wasm).absolute()), *paths)
            if compiler_wasm is not None:
                if not kernel or self_host:
                    raise ValueError("compiler replay requires a kernel client")
                Path(tmp, "compiler.sator").write_bytes((ROOT / "opera/compiler.sator").read_bytes())
            if replay is not None:
                paths[:0] = ["replay", *(str(Path(p).absolute()) for p in replay)]
            if compiler_wasm is not None:
                paths[:0] = ["compiler", str(Path(compiler_wasm).absolute())]
            if self_host:
                paths.append("self-host")
            if wasm is not None:
                if binary64 and observation is None and not all_inputs:
                    raise ValueError("Wasm requires a binary64 observation")
                paths[:0] = ["wasm", str(Path(wasm).absolute())]
            if all_inputs:
                paths.append("all-inputs")
            if observation is not None:
                result, args = observation
                paths.extend(["observe", str(result), *map(str, args)])
            if files:
                kind, path = files[0]
                index = 2 if wasm is not None else 0
                paths[index:index] = [kind, str(Path(path).absolute())]
                if binary64 and kind == "verilog":
                    Path(tmp, "hardware.v").write_bytes(hardware())
                directory = "--direct-" + kind
            elif bundle is None:
                if wasm is None or binary64 != (observation is not None or all_inputs):
                    raise ValueError("expected scalar Wasm or binary64 Wasm with an observation")
                directory = "--direct-wasm"
            else:
                directory = Path(bundle).absolute()
                if binary64:
                    Path(tmp, "rotas.rs").write_bytes((ROOT / "src/kernel/rotas.rs").read_bytes())
            return run(*flags, "--run", driver, lean,
                       directory, entry, str(len(sources)), *paths)

        def check_module(src, contract, order, masks, module):
            paths = [str(Path(p).absolute()) for p in (src, contract, order, masks, module)]
            return run(*flags, "--run", driver,
                       lean, "--bootstrap", *paths)

        def make_seed(source):
            artifact = Path(tmp, "seed.wasm")
            if artifact.exists():
                raise ValueError("expected a fresh seed directory")
            result = run(*flags, "--run", driver, str(Path(source).absolute()))
            accepted = re.fullmatch(r"TENET_ACCEPT self-host ([1-9][0-9]*) ([1-9][0-9]*)\n", result.stdout)
            if result.returncode or not accepted:
                raise SystemExit(result.stdout or "missing seed verdict")
            data = artifact.read_bytes()
            if len(data) != int(accepted[2]):
                raise SystemExit("seed output size mismatch")
            return int(accepted[1]), data

        def compile_source(source, entry, mode, contracts, *, compiler_wasm=None, unified_wasm=None,
                           review_wasm=None, review_device=None):
            artifact = Path(tmp, "candidate.bin")
            intermediate = Path(tmp, "intermediate.wasm")
            artifact.unlink(missing_ok=True)
            intermediate.unlink(missing_ok=True)
            seed = [] if compiler_wasm is None else ["--compiler-wasm", str(Path(compiler_wasm).absolute())]
            if unified_wasm is not None:
                if seed or mode not in ("linked", "binary64", "kernel", "elf64", "rtl64", "ptx64",
                                        "ptx", "elf", "verilog"):
                    raise ValueError("unsupported unified compilation mode or multiple compilers")
                seed = ["--unified-wasm", str(Path(unified_wasm).absolute())]
            if review_wasm is not None:
                if unified_wasm is None:
                    raise ValueError("review requires a unified compiler")
                seed = ["--review-unified", seed[1], str(Path(review_wasm).absolute())]
            if review_device is not None:
                if review_wasm is None:
                    raise ValueError("expected a Wasm intermediate")
                seed += ["--device", str(Path(review_device).absolute())]
            result = run(*flags, "--run", driver, ROOT / "opera", mode,
                         str(Path(source).absolute()), entry, *seed, *contracts)
            if result.returncode:
                raise SystemExit(result.stdout or "compilation failed")
            response = result.stdout
            if seed:
                marker = f"OPERA_REBUILT {1 if mode == 'binary64' else 2}\n"
                if unified_wasm is not None:
                    marker = "OPERA_UNIFIED\n"
                if not response.startswith(marker):
                    raise SystemExit("missing OPERA stage review")
                response = response[len(marker):]
            if review_wasm is not None:
                if response != f"OPERA_REVIEWED {mode} {len(contracts)}\n":
                    raise SystemExit("unexpected unified review response")
                review = Path(tmp, "review")
                return [review / f"{i}.sator" for i in range(1 + len(contracts))], review / "application.wasm"
            data = artifact.read_bytes()
            if mode in ("ptx64", "rtl64", "elf64") or (
                    unified_wasm is not None and mode in ("ptx", "verilog", "elf")):
                wasm = intermediate.read_bytes()
                if not data or not wasm or response != f"OPERA_CANDIDATE {mode} {len(data)} {len(wasm)}\n":
                    raise SystemExit("unexpected device compiler response")
                return data, wasm
            if not data or response != f"OPERA_CANDIDATE {mode} {len(data)}\n":
                raise SystemExit("unexpected compiler response")
            return data

        def review_portable(source, entry, compiler, wasm, elf, ptx, verilog, *, contracts=(), observation=None,
                            reference=None):
            if len(contracts) >= 64 or (portable_scalar and observation is not None):
                raise ValueError("invalid portable contract or observation request")
            files = [str(Path(p).absolute()) for p in (compiler, wasm, elf, ptx, verilog)]
            if portable and observation is None and contracts:
                files.append("laws")
            files.extend(str(Path(p).absolute()) for p in contracts)
            if reference is not None:
                if not portable or observation is not None:
                    raise ValueError("reference requires universal binary64 review")
                files.extend(["reference", str(Path(reference).absolute())])
            if observation is not None:
                result, inputs = observation
                files.extend(["observe", str(result), *map(str, inputs)])
            relay = [lean] if portable_scalar else []
            return run(*flags, "--run", driver, *relay, ROOT / "opera", str(Path(source).absolute()), entry, *files)

        def build_portable(source, entry, compiler, contracts, observation, reference=None):
            mode = "scalar" if portable_scalar else "binary64"
            files = [Path(tmp, name) for name in ("app.wasm", "app.elf", "app.ptx", "app.v")]
            if any(f.exists() for f in files):
                raise ValueError("expected a fresh portable output directory")
            generated = compiler is None
            image = Path(tmp, "portable.wasm") if generated else Path(compiler).absolute()
            p = run(*flags, "--run", emitter, ROOT / "opera",
                    Path(source).absolute(), entry, "--from-source" if generated else image, mode)
            if p.returncode or p.stdout != f"OPERA_CANDIDATES {mode} {5 if generated else 4}\n":
                raise SystemExit(p.stdout or "portable compilation failed")
            result = review_portable(source, entry, image, *files, contracts=contracts,
                                     observation=observation, reference=reference)
            require_portable(result, portable, portable and observation is None, contracts, reference)
            if generated:
                files.append(image)
            return result.stdout, {f.name: f.read_bytes() for f in files}

        if emit:
            yield build_portable
        elif portable or portable_scalar:
            yield review_portable
        elif pipeline:
            yield compile_source
        elif seed:
            yield make_seed
        else:
            yield check_module if bootstrap else verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", nargs="+")
    parser.add_argument("--entry")
    parser.add_argument("--contract", action="append", default=[])
    parser.add_argument("--evidence")
    parser.add_argument("--binary64", action="store_true")
    parser.add_argument("--reference", type=Path, help="match an independent two-argument F64 kernel for all inputs")
    parser.add_argument("--all-inputs", action="store_true", help="verify a direct F64 arithmetic entry for all input pairs")
    parser.add_argument("--kernel", action="store_true")
    parser.add_argument("--unified-wasm", help="check the unified compiler and internal transfers")
    parser.add_argument("--compiler-wasm", help="reproduce compilation with the reviewed OPERA seed")
    parser.add_argument("--replay", nargs=2, metavar=("INPUT", "OUTPUT"), help="check a mutable kernel invocation")
    parser.add_argument("--self-host", action="store_true")
    parser.add_argument("--tensor", action="store_true",
                        help="check resolved tensor sources against an entire Wasm module")
    parser.add_argument("--wasm")
    standalone = parser.add_mutually_exclusive_group()
    standalone.add_argument("--all-targets", nargs=3, metavar=("ELF", "PTX", "VERILOG"),
                            help="check all four portable scalar or binary64 outputs together")
    standalone.add_argument("--elf", help="standalone Linux x86-64 stack executable")
    standalone.add_argument("--verilog", help="combinational scalar or sequential binary64 Verilog")
    standalone.add_argument("--ptx", help="integer or binary64 PTX batch kernel")
    parser.add_argument("--result")
    parser.add_argument("--arg", action="append", default=[])
    args = parser.parse_args()
    if args.reference is not None and not (args.all_inputs and args.all_targets):
        parser.error("--reference requires --all-inputs and --all-targets")
    if args.entry is None:
        args.entry = "compile" if args.self_host else "main"
    target = next((k for k in ("elf", "ptx", "verilog") if getattr(args, k) is not None), None)
    if args.unified_wasm is not None and (
            args.compiler_wasm is not None or args.self_host or args.tensor
            or args.evidence is not None or not args.wasm or len(args.sources) != 1 or len(args.contract) >= 64):
        parser.error("--unified-wasm requires one source and direct application Wasm without another compiler")
    if args.self_host:
        args.kernel = True
        if len(args.sources) != 1 or args.entry != "compile":
            parser.error("--self-host requires one compiler source and the compile entry")
    if args.compiler_wasm is not None and (not args.kernel or args.self_host):
        parser.error("--compiler-wasm requires --kernel and excludes --self-host")
    if args.replay and (not args.kernel or args.self_host):
        parser.error("--replay requires --kernel and excludes --self-host")
    if args.tensor and args.kernel:
        parser.error("--tensor cannot be combined with --kernel or --self-host")
    if args.kernel and (args.binary64 or args.contract or args.evidence is not None or
                        args.result is not None or args.arg or args.wasm is None):
        parser.error("--kernel requires only sources, entry and --wasm")
    if args.tensor and (not args.wasm or args.binary64 or args.result is not None or args.arg
                        or args.contract or args.evidence is not None):
        parser.error("--tensor expects --wasm FILE, optional --entry and resolved sources only")
    if args.binary64 and target:
        if args.evidence is not None:
            parser.error("binary64 device review expects a standalone artifact")
    elif target and (args.binary64 or args.kernel or args.tensor or args.evidence is not None or
                     args.result is not None or args.arg
                     or (args.wasm is not None and args.unified_wasm is None)):
        parser.error(f"--{target} requires only scalar sources, contracts and an entry")
    if target is None and args.evidence is None and (args.wasm is None or (not args.binary64 and args.result is not None)):
        parser.error("expected --evidence DIR or a standalone --wasm FILE")
    if args.all_inputs and (not args.binary64 or not args.wasm or args.evidence is not None
                            or (args.contract and len(args.sources) != 1) or args.result is not None or args.arg):
        parser.error("--all-inputs requires --binary64 and direct Wasm without observations. Exact contracts require one source")
    if args.binary64 and args.result is None and not args.all_inputs:
        parser.error("--binary64 requires --result")
    if args.arg and args.result is None:
        parser.error("--arg requires --result")
    obs = None if args.result is None else (args.result, args.arg)
    if args.all_targets:
        if not args.unified_wasm or args.kernel or (not args.binary64 and obs is not None):
            parser.error("--all-targets requires a portable scalar or binary64 --unified-wasm request")
        with verifier(portable=args.binary64, portable_scalar=not args.binary64) as review:
            result = review(args.sources[0], args.entry, args.unified_wasm, args.wasm, *args.all_targets,
                            contracts=args.contract, observation=obs, reference=args.reference)
        require_portable(result, args.binary64, args.all_inputs, args.contract, args.reference)
        print(result.stdout, end="")
        return
    kind = "scalar" if obs is None else "observation"
    if args.kernel:
        kind = "self-host" if args.self_host else "kernel-replay" if args.replay else "kernel-wasm"
        if args.compiler_wasm is not None:
            kind += "-compiled"
    elif args.tensor:
        kind = "tensor-wasm"
    elif args.all_inputs:
        kind = "binary64-all-inputs" + ("-" + target if target else "")
    elif args.binary64:
        kind = "binary64-wasm" if args.wasm is not None else "binary64"
        if args.evidence is None:
            kind = "direct-binary64-" + (target or "wasm")
    elif args.evidence is None:
        kind = "direct-" + (target or "wasm")
    elif args.wasm is not None:
        kind += "-wasm"
    with verifier(binary64=args.binary64, kernel=args.kernel, tensor=args.tensor) as verify:
        result = verify(args.evidence, args.entry, args.sources, args.contract, obs,
                        wasm=args.wasm, elf=args.elf, verilog=args.verilog, ptx=args.ptx, self_host=args.self_host,
                        replay=args.replay, compiler_wasm=args.compiler_wasm, unified_wasm=args.unified_wasm,
                        all_inputs=args.all_inputs)
    if args.all_inputs:
        require_universal(result, kind, args.contract)
    elif result.returncode or not re.fullmatch(rf"TENET_ACCEPT {kind} [0-9]+\n", result.stdout):
        raise SystemExit(result.stdout or "missing verdict")
    if args.unified_wasm is not None:
        print("TENET_ACCEPT unified-" + result.stdout.removeprefix("TENET_ACCEPT "), end="")
    else:
        print(result.stdout, end="")


if __name__ == "__main__":
    main()
