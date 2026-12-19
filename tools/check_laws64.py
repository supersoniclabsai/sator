"""Run universal F64 laws on portable OPERA and try synthetic substitutions."""
from pathlib import Path
import subprocess
import sys
import tempfile

from verify import ROOT, verifier


def check(tmp, tenet):
    src = ROOT / "examples/formula64/main.sator"
    spec = src.with_name("spec.sator")
    reference = src.with_name("reference.sator")
    law = spec.read_text()
    out = tmp / "app"

    def run(*args):
        return subprocess.run(args, cwd=tmp, capture_output=True, text=True, timeout=1200)

    def fixture(label, text):
        file = tmp / (label + ".sator")
        file.write_text(text)
        return file

    options = ["--binary64", "--all-inputs", "--contract", spec]
    build = run(sys.executable, ROOT / "tools/compile_sator.py", src, *options, "--all-targets",
                "--from-source", "-o", out)
    if build.returncode or not build.stdout.startswith("TENET_ACCEPT portable-binary64-laws 1\n"):
        raise SystemExit(f"missing universal law verdict: {build}")
    print(build.stdout, end="", flush=True)
    compiler = out / "portable.wasm"
    files = [out / ("app." + ext) for ext in ("wasm", "elf", "ptx", "v")]

    extra = law.replace("exact_product", "renamed").replace("actual", "found").replace("expected", "want")
    second = fixture("second", extra)
    request = ["--unified-wasm", compiler, "--wasm", files[0], "--all-targets", *files[1:]]
    p = run(tenet, "verify", src, *options, "--contract", second, "--reference", reference, *request)
    if p.returncode or "against the reference for all pairs of F64 input bits (2 laws," not in p.stdout:
        raise SystemExit(f"missing combined verdict: {p}")
    print("synthetic second law", p.stdout, end="", flush=True)

    def compile_set(path):
        images = []
        for ext in ("wasm", "elf", "ptx", "verilog"):
            image = path.with_suffix("." + ext)
            flags = [] if ext == "wasm" else ["--" + ext]
            p = run("node", ROOT / "tools/opera.mjs", compiler, path, "--portable", "--binary64", *flags,
                    "-o", image)
            if p.returncode:
                raise SystemExit(f"synthetic compilation failed: {p}")
            images.append(image)
        return images

    different = fixture("different", src.read_text().replace("(x - y)", "(y - x)"))
    other = compile_set(different)
    other_law = fixture("alternate", law.replace("(a - b)", "(b - a)"))
    # The helper and entry have identical arithmetic. A law about the helper
    # still cannot authorize the selected entry at index one.
    two = fixture("two", src.read_text().replace("main(", "helper(") + "\n" + src.read_text())
    both = compile_set(two)
    with verifier(portable=True) as review:
        def verdict(label, contracts, program=src, images=files, ref=None, count=None):
            p = review(program, "main", compiler, *images, contracts=contracts, reference=ref)
            if count is not None:
                kind = "reference-laws" if ref else "laws"
                if p.returncode or p.stdout != f"TENET_ACCEPT portable-binary64-{kind} {count}\n":
                    raise SystemExit(f"missing synthetic law acceptance for {label}: {p}")
            elif not p.returncode or "TENET_ACCEPT" in p.stdout or "--all-inputs requires matching" not in p.stdout:
                raise SystemExit(f"unexpected synthetic verdict for {label}: {p}")
            print("synthetic", label, "accepted" if count is not None else "rejected", p.returncode, flush=True)

        verdict("valid alternate", [other_law], different, other, count=1)
        verdict("valid alternate under original law", [spec], different, other)
        verdict("original source with alternate outputs", [spec], src, other)
        verdict("incorrect law with valid reference", [other_law], ref=reference)
        verdict("incorrect reference with valid law", [spec], ref=different)
        verdict("entry at index one", [fixture("combined", law + "\n" + extra)], two, both, count=2)
        verdict("call to identical helper", [fixture("helper", law.replace("main(", "helper("))], two, both)
        verdict("empty second file", [spec, fixture("empty", "# law\n")])
        verdict("duplicate law names", [spec, spec])
        verdict("false trailing law", [spec, fixture("trailing", extra.replace("a - b", "a + b"))])
        comparison = "bits_lo(actual) == bits_lo(expected) && bits_hi(actual) == bits_hi(expected)"
        for label, old, new in [
            ("swapped", "main(a, b)", "main(b, a)"),
            ("self", "bits_hi(expected)", "bits_hi(actual)"),
            ("low_twice", "bits_hi(", "bits_lo("),
            ("one_word", comparison, "bits_lo(actual) == bits_lo(expected)"),
            ("disjunction", "&&", "||"),
            ("nan_equality", comparison, "actual == expected"),
            ("constant", comparison, "true"),
            ("injection", "end", "end\naxiom forged : False"),
        ]:
            if old not in law:
                raise SystemExit("missing mutation site " + label)
            verdict(label, [fixture(label, law.replace(old, new))])
        for i, path in enumerate(files):
            hybrid = files.copy()
            hybrid[i] = other[i]
            verdict("changed " + path.name, [spec], images=hybrid)

    unpublished = tmp / "invalid"
    p = run(sys.executable, ROOT / "tools/compile_sator.py", src, "--binary64", "--all-inputs",
            "--contract", other_law, "--all-targets", "--unified-wasm", compiler, "-o", unpublished)
    if not p.returncode or "--all-inputs requires matching" not in p.stderr or unpublished.exists():
        raise SystemExit(f"invalid contract reached publication: {p}")
    print("synthetic bad contract stopped before publication", p.returncode, flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="laws64-") as folder:
        check(Path(folder), Path(sys.argv[1]).resolve(strict=True))
