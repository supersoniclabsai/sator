"""Package the self-hosting OPERA compiler as one reviewable SATOR source."""
import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "opera"


def assemble():
    # Both standalone modules export compile. Only rename their declarations.
    # Fail if either starts calling compile or changes the export signature.
    parts = []
    for name, export in [("compiler", "kernel_wasm"), ("wasm", "scalar_wasm"),
                         ("scalar", None), ("float", None), ("driver", None)]:
        source = (ROOT / (name + ".sator")).read_bytes()
        if export:
            signature = b"kernel def compile(input: Array(U32)): Array(U32)"
            if source.count(signature) != 1 or source.count(b"compile(") != 1:
                raise SystemExit(f"ambiguous compile declaration in {name}.sator")
            source = source.replace(signature, signature.replace(b"compile", export.encode("ascii")))
        parts.append(source)
    return b"\n".join(parts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-o", required=True, type=Path, dest="output")
    args = parser.parse_args()
    if args.output.suffix != ".sator":
        parser.error("expected a new .sator output")
    source = assemble()
    try:
        with args.output.open("xb") as f:
            f.write(source)
    except OSError as error:
        raise SystemExit(str(error)) from error
    print(f"OPERA wrote {args.output} ({len(source)} bytes)")
