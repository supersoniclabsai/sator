#!/bin/bash
# Run from the project root on Apple Silicon with a trusted, matching seed.
# All transfers after the first Wasm stage use only the assembled source.
set -euo pipefail
if [[ $# -lt 2 || $# -gt 3 || "$(uname -sm)" != 'Darwin arm64' ]]; then
    echo 'usage on Apple Silicon: bash tools/build_apple.sh SEED.wasm NEW_DIRECTORY [-O0|-O1|-O2|-O3]' >&2
    exit 2
fi
seed=$1
out=$2
level=${3:--O1}
case "$level" in -O[0-3]) ;; *) echo 'expected -O0 through -O3' >&2; exit 2 ;; esac
test -f "$seed"
mkdir -p "$(dirname "$out")"
mkdir "$out"
out=$(cd "$out" && pwd)
work=$(mktemp -d "$out/stages.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
cache=${SWIFT_MODULECACHE_PATH:-$work/modules}
cp "$seed" "$out/seed.wasm"
swiftc -warnings-as-errors -O -module-cache-path "$cache" tools/apple.swift opera/swift/Files.swift -o "$work/apple"
python3 tools/assemble_opera.py --native -o "$out/opera.sator"
PATH= "$work/apple" "$out/seed.wasm" compile compile opera/compiler.sator -o "$work/rebuilt.wasm"
cmp "$out/seed.wasm" "$work/rebuilt.wasm"
PATH= "$work/apple" "$out/seed.wasm" compile compile_large opera/compiler.sator -o "$work/large.wasm"
PATH= "$work/apple" "$work/large.wasm" compile_large compile "$out/opera.sator" -o "$out/opera.wasm"
for pair in macos-arm64=opera linux-x64=opera-linux-x64 windows-x64=opera-windows-x64.exe swift=opera.swift c=opera.c; do
    target=${pair%%=*}
    file=${pair#*=}
    PATH= "$work/apple" "$out/opera.wasm" --native bootstrap "$out/opera.sator" --target "$target" "$level" -o "$work/$file"
    if [[ $target == macos-arm64 ]]; then
        codesign --verify --strict "$work/$file"
        PATH= "$work/opera" bootstrap "$out/opera.sator" --target macos-arm64 "$level" -o "$work/two"
        cmp "$work/opera" "$work/two"
        PATH= "$work/two" bootstrap "$out/opera.sator" --target macos-arm64 "$level" -o "$out/opera"
        codesign --verify --strict "$out/opera"
    else
        PATH= "$out/opera" bootstrap "$out/opera.sator" --target "$target" "$level" -o "$out/$file"
    fi
    cmp "$out/$file" "$work/$file"
done
PATH= "$out/opera" bootstrap "$out/opera.sator" --target wasm -o "$work/roundtrip.wasm"
cmp "$out/opera.wasm" "$work/roundtrip.wasm"
[[ $(PATH= "$out/opera" run examples/soma.sator) == 42 ]]
(cd "$out" && shasum -a 256 seed.wasm opera.sator opera.wasm opera opera-linux-x64 \
    opera-windows-x64.exe opera.swift opera.c > SHA256SUMS && shasum -a 256 -c SHA256SUMS)
echo "OPERA $level in $out"
