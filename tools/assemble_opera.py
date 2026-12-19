"""Package the self-hosting OPERA compiler as one reviewable SATOR source."""
import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "opera"


# Keep standalone writer calls distinct from like-named bootstrap
# helpers. Only the listed function names followed by "(" are renamed.
WRITERS = [
    ("linux", {"put": "elf_put", "digit": "elf_digit", "finish": "elf_finish",
               "startup": "elf_startup", "condition": "elf_condition",
               "instruction": "elf_instruction", "compile": "scalar_elf"}),
    ("text", {}),
    ("verilog", {"width": "rtl_width", "compile": "scalar_rtl"}),
    ("ptx", {"header": "ptx_header", "opcode": "ptx_opcode",
             "predicate": "ptx_predicate", "compile": "scalar_ptx"}),
    ("rtl64", {"compile": "fp_rtl"}),
    ("ptx64", {"signature": "ptx_signature", "compile": "fp_ptx"}),
    ("elf64", {}),
]


def writers():
    for name, renames in WRITERS:
        src = (ROOT / (name + ".sator")).read_bytes()
        if name != "linux":
            renames = {"put": "device_put", **renames}
        for old, new in renames.items():
            src = src.replace((old + "(").encode(), (new + "(").encode())
        yield src


def assemble(portable=False):
    # Both standalone modules export compile. Only rename their declarations.
    # Fail if either starts calling compile or changes the export signature.
    parts = []
    for name, export in [("compiler", "kernel_wasm"), ("wasm", "scalar_wasm"),
                         ("scalar", None), ("float", None)]:
        source = (ROOT / (name + ".sator")).read_bytes()
        if export:
            signature = b"kernel def compile(input: Array(U32)): Array(U32)"
            if source.count(signature) != 1 or source.count(b"compile(") != 1:
                raise SystemExit(f"ambiguous compile declaration in {name}.sator")
            source = source.replace(signature, signature.replace(b"compile", export.encode("ascii")))
        parts.append(source)
    if portable:
        parts.extend(writers())
    parts.append((ROOT / ("portable.sator" if portable else "driver.sator")).read_bytes())
    return b"\n".join(parts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-o", required=True, type=Path, dest="output")
    parser.add_argument("--portable", action="store_true", help="embed the scalar and F64 device writers")
    args = parser.parse_args()
    if args.output.suffix != ".sator":
        parser.error("expected a new .sator output")
    source = assemble(args.portable)
    try:
        with args.output.open("xb") as f:
            f.write(source)
    except OSError as error:
        raise SystemExit(str(error)) from error
    print(f"OPERA wrote {args.output} ({len(source)} bytes)")
