"""Build a portable OPERA distribution from the reviewed sources using Lean."""
import argparse
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from assemble_opera import assemble
from verify import ROOT, verifier


GUIDE = b"""# Portable OPERA

Use a trusted compiler and Node. Run the commands from this directory.
Each output path must be new.

```sh
node tools/opera.mjs portable.wasm portable.sator -o next.wasm
cmp portable.wasm next.wasm
node tools/opera.mjs portable.wasm examples/scan.sator --entry main -o scan.wasm
node tools/opera.mjs portable.wasm examples/linked/main.sator --portable --linked -o main.wasm
node tools/opera.mjs portable.wasm examples/linked/main.sator --portable --elf -o main.elf
node tools/opera.mjs portable.wasm examples/arithmetic64/main.sator --portable --binary64 -o sum.wasm
node tools/opera.mjs portable.wasm examples/checked64/tree.sator --portable --binary64 --verilog -o tree.v
```

Use --elf, --ptx or --verilog for linked scalar or binary64 device output.
For F64 Verilog keep both hardware files in opera/. The other modes need
only tools/opera.mjs and portable.wasm. Select an entry before -o.
Without a prefix or mode the entry names a bootstrap kernel.

Node runs the compiler without checking proofs. Review the original source,
contract, compiler and artifacts with a separately trusted TENET checkout.
Self-compilation alone cannot exclude shared errors.

```sh
tenet verify portable.sator --self-host --wasm portable.wasm
tenet verify examples/linked/main.sator --contract examples/linked/spec.sator --unified-wasm portable.wasm --wasm main.wasm --elf main.elf
tenet verify examples/arithmetic64/main.sator --binary64 --all-inputs --unified-wasm portable.wasm --wasm sum.wasm
```
"""


def package():
    src = assemble(portable=True)
    with TemporaryDirectory(prefix="opera-package-") as folder:
        path = Path(folder) / "portable.sator"
        path.write_bytes(src)
        with verifier(seed=True) as generate:
            count, wasm = generate(path)
    files = {"README.md": GUIDE, "portable.sator": src, "portable.wasm": wasm}
    for name in ("LICENSE", "tools/opera.mjs", "opera/fpu64.v", "opera/rtl64.v",
                 "examples/scan.sator", "examples/arithmetic64/main.sator",
                 "examples/linked/main.sator", "examples/linked/spec.sator",
                 "examples/checked64/tree.sator", "examples/checked64/spec.sator"):
        files[name] = (ROOT / name).read_bytes()
    blob = BytesIO()
    with ZipFile(blob, "w") as archive:
        for name, data in sorted(files.items()):
            info = ZipInfo("OPERA/" + name)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, compress_type=ZIP_DEFLATED)
    return count, blob.getvalue()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-o", required=True, type=Path, dest="output")
    output = parser.parse_args().output
    if output.suffix != ".zip" or output.exists() or output.is_symlink():
        parser.error("expected a new .zip output")
    count, data = package()
    with output.open("xb") as file:
        file.write(data)
    print(f"Lean built and replayed {count} functions, packaged {output} ({len(data)} bytes)")
