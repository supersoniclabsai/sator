"""Review the SATOR-only scalar translation against the source and contracts."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from check_compiler_wasm import NODE
from check_ice40 import WASM
from verify import ROOT, verifier


def check_schedule(words, name, path):
    tags = "word bit select add sub mul band bor bxor eq ne lt le gt ge".split()
    params = 3 if name == "ripple" else 4
    header = [len(name), params, words[2], words[3], int(name == "disjoint"),
              *name.encode("ascii"), *([0] * params)]
    if words[:len(header)] != header or len(words) != len(header) + words[2] * 4:
        raise SystemExit(f"bad MIR header for {name}")
    lines = [str(words[3])]
    for at in range(len(header), len(words), 4):
        tag, *args = words[at:at + 4]
        n = 1 if tag < 2 else 3 if tag == 2 else 2
        if any(args[n:]):
            raise SystemExit("nonzero unused operand")
        lines.append(" ".join([tags[tag], *map(str, args[:n])]))
    schedule = ("\n".join(lines) + "\n").encode("ascii")
    if path.read_bytes() != schedule:
        raise SystemExit(f"different target IR for {name}")
    path.write_bytes(schedule)


def direct_review(review, tmp, adder, rules):
    """No Rust evidence exists yet. Also check two synthetic mutations."""
    for name in ("ripple", "decide_lt", "disjoint"):
        source = adder if name == "ripple" else rules
        law = adder.with_name("spec.sator") if name == "ripple" else rules.with_name("comparison_contract.sator")
        count = 1 if name == "ripple" else 2
        result = review(None, name, [source], [law], wasm=tmp / (name + ".wasm"))
        if result.returncode or result.stdout != f"TENET_ACCEPT direct-wasm {count}\n":
            raise SystemExit(result.stdout or "missing standalone verdict")
        print(name, result.stdout.strip(), flush=True)

    law = adder.with_name("spec.sator")
    broken = tmp / "broken.sator"
    broken.write_bytes(adder.read_bytes().replace(b"s0 = p0 ^ cin", b"s0 = p0 | cin"))
    false_law = tmp / "false.sator"
    false_law.write_bytes(law.read_bytes().replace(b" == ", b" != "))
    for source, spec, module, reason in (
        (broken, law, "ripple", "expected the exact unoptimized scalar Wasm module"),
        (adder, law, "disjoint", "expected the exact unoptimized scalar Wasm module"),
        (adder, false_law, "ripple", "kernel replay failed"),
    ):
        reject = review(None, "ripple", [source], [spec], wasm=tmp / (module + ".wasm"))
        if not reject.returncode or reason not in reject.stdout:
            raise SystemExit(reject.stdout or "invalid direct translation accepted")
        print("direct rejection:", reject.stdout.splitlines()[0], flush=True)


def main(tenet, tmp):
    opera = tenet.with_name("opera" + tenet.suffix)
    compiler = ROOT / "opera/compiler.sator"
    adder = ROOT / "examples/adder/ripple.sator"
    rules = ROOT / "opera/comparison.sator"

    def run(*args):
        subprocess.run(args, check=True, cwd=tmp, timeout=120)

    run(opera, "check", compiler, ROOT / "opera/scalar.sator")
    run(opera, "bootstrap", "-o", "seed.wasm")
    run("node", ROOT / "tools/opera.mjs", "seed.wasm", compiler, "-o", "second.wasm")
    run("node", ROOT / "tools/check_scalar_host.mjs")
    # The reference compiler has not supplied any inputs to the scalar reader.
    with verifier() as review:
        direct_review(review, tmp, adder, rules)
        for name in ("ripple", "decide_lt", "disjoint"):
            source = adder if name == "ripple" else rules
            law = adder.with_name("spec.sator") if name == "ripple" else rules.with_name("comparison_contract.sator")
            bundle = tmp / name
            run(tenet, "evidence", source, "--contract", law, "--entry", name, "--no-opt", "-o", bundle)
            words = json.loads((tmp / (name + ".json")).read_text(encoding="ascii"))
            check_schedule(words, name, bundle / "target.ir")
            image = (tmp / (name + ".wasm")).read_bytes()
            artifact = bundle / "module.wasm"
            if image != artifact.read_bytes():
                raise SystemExit(f"different Wasm for {name}")
            artifact.write_bytes(image)
            result = review(bundle, name, [source], [law])
            if result.returncode or not result.stdout.startswith("TENET_ACCEPT scalar "):
                raise SystemExit(result.stdout or "missing scalar verdict")
            print(name, words[2], "instructions,", len(image), "bytes,", result.stdout.strip(), flush=True)
            # A different valid image must not survive the same proof.
            other = "decide_lt" if name == "ripple" else "ripple"
            if name == "ripple":
                published = tmp / "ripple.wasm"
                observed = ("31", ["15", "15", "1"])
                valid = review(bundle, name, [source], [law], observed, wasm=published)
                if valid.returncode or valid.stdout != "TENET_ACCEPT observation-wasm 1\n":
                    raise SystemExit(valid.stdout or "missing external Wasm verdict")
                print(valid.stdout.strip(), flush=True)
                wrong = review(bundle, name, [source], [law], wasm=tmp / (other + ".wasm"))
                if not wrong.returncode or "external Wasm artifact mismatch" not in wrong.stdout:
                    raise SystemExit(wrong.stdout or "wrong external Wasm accepted")
                print("external swap:", wrong.stdout.strip(), flush=True)
            artifact.write_bytes((tmp / (other + ".wasm")).read_bytes())
            reject = review(bundle, name, [source], [law])
            if not reject.returncode or "scalar type, limit or artifact mismatch" not in reject.stdout:
                raise SystemExit(reject.stdout or "missing rejection")
            print(name, "different image:", reject.stdout.strip(), flush=True)

    run("node", "-e", WASM, "ripple.wasm")
    decisions = subprocess.check_output(["node", "-e", NODE], cwd=tmp, text=True, timeout=60)
    if len(decisions.splitlines()) != 10000:
        raise SystemExit("incomplete comparison sweep")
    print("10000 synthetic tuples, 20000 optimizer decisions match the reference calculations")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="opera-scalar-host-") as tmp:
        main(Path(sys.argv[1]).resolve(strict=True), Path(tmp))
