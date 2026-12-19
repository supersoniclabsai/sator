"""Switch an isolated checkout after Lean builds the reviewer, before any verdict."""
from pathlib import Path
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def check(tmp):
    for folder in ("proof", "opera", "verifier"):
        shutil.copytree(ROOT / folder, tmp / folder, ignore=shutil.ignore_patterns("*.olean", ".lake"))
    shutil.copyfile(ROOT / "lean-toolchain", tmp / "lean-toolchain")
    (tmp / "tools").mkdir()
    shutil.copyfile(ROOT / "tools/verify.py", tmp / "tools/verify.py")
    sys.path.insert(0, str(tmp / "tools"))
    import verify

    # verify.py locates the checkout one level above its tools directory.
    source = ROOT / "examples/shifts64/main.sator"
    contract = source.with_name("spec.sator")
    observation = ("1072693250", ["1.0000000000000002", "33"])
    if verify.ROOT != tmp:
        raise SystemExit("expected an isolated checkout")
    with verify.verifier(portable=True, emit=True) as compile_source:
        for name in ("PortableMain.lean", "PortableEmit.lean"):
            (tmp / "verifier" / name).rename(tmp / (name + ".old"))
        verdict, files = compile_source(source, "main", None, [contract], observation)
        if verdict != "TENET_ACCEPT portable-binary64 1\n":
            raise SystemExit(verdict)
        print(verdict, end="", flush=True)
    web = tmp / "app.wasm"
    web.write_bytes(files["app.wasm"])
    with verify.verifier(binary64=True) as review:
        driver = tmp / "verifier/FloatMain.lean"
        driver.rename(tmp / "FloatMain.lean.old")
        for changed in (False, True):
            if changed:
                web.write_bytes(files["app.wasm"][:-1])
            p = review(None, "main", [source], [contract], observation, wasm=web)
            if changed:
                if not p.returncode or "TENET_ACCEPT" in p.stdout or "binary64 Wasm artifact mismatch" not in p.stdout:
                    raise SystemExit(f"missing synthetic truncation rejection: {p}")
            elif p.returncode or p.stdout != "TENET_ACCEPT direct-binary64-wasm 1\n":
                raise SystemExit(f"missing direct acceptance: {p}")
            print(p.stdout, end="", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(folder).resolve())
