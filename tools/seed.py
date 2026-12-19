"""Build the first OPERA Wasm compiler from SATOR source using Lean alone."""
import argparse
from pathlib import Path

from verify import verifier


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("-o", required=True, type=Path, dest="output")
    args = parser.parse_args()
    if args.output.exists() or args.output.is_symlink():
        parser.error("output already exists")
    with verifier(seed=True) as generate:
        count, data = generate(args.source)
    try:
        with args.output.open("xb") as output:
            output.write(data)
    except OSError as error:
        raise SystemExit(str(error)) from error
    print(f"Lean built and replayed {count} functions, wrote {args.output} ({len(data)} bytes)")


if __name__ == "__main__":
    main()
