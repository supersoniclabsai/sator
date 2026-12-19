"""Exercise the independent source-to-Rust checker on the live OPERA pass."""
from pathlib import Path
import subprocess
import sys
import tempfile

from verify import ROOT, verifier


def main(tenet, tmp):
    src = ROOT / "opera/comparison.sator"
    contract = ROOT / "opera/comparison_contract.sator"
    module = ROOT / "src/mir/comparison.rs"
    order, masks = tmp / "decide_lt", tmp / "disjoint"
    for bundle in (order, masks):
        subprocess.run([tenet, "evidence", src, "--contract", contract,
                        "--entry", bundle.name, "-o", bundle], check=True)

    with verifier(bootstrap=True) as check:
        def expect(label, left, right, file, rejection=None):
            r = check(src, contract, left, right, file)
            if rejection is None:
                good = r.returncode == 0 and r.stdout == "TENET_ACCEPT bootstrap 2\n"
            else:
                good = (r.returncode != 0 and rejection in r.stdout
                        and "TENET_ACCEPT" not in r.stdout)
            if not good:
                raise SystemExit(f"{label} failed ({r.returncode})\n{r.stdout}")
            print(label, r.stdout.strip(), flush=True)

        expect("checked-in module", order, masks, module)
        expect("swapped entries", masks, order, module, "binding mismatch")
        text = module.read_bytes()
        for old, new in [(b"v1 < v2", b"v1 <= v2"), (b"v5 | v7", b"v5 & v7"),
                         (b"v1 < v2", b"v1 < v2; panic!()")]:
            if text.count(old) != 1:
                raise SystemExit(f"missing mutation site {old!r}")
            changed = tmp / "edited.rs"
            changed.write_bytes(text.replace(old, new))
            expect(f"synthetic mutation {new!r}", order, masks, changed,
                   "Rust module mismatch")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="sator-bootstrap-") as tmp:
        main(Path(sys.argv[1]).resolve(strict=True), Path(tmp))
