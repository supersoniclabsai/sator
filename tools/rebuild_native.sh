#!/bin/bash
# From the repository root, start with a trusted OPERA executable or Wasm
# seed. Stage one can rebuild both the source and the native executable.
set -euo pipefail
export LC_ALL=C
mode=native
if [[ ${1:-} == --seed || ${1:-} == --upgrade ]]; then
    mode=${1#--}
    shift
fi
if [[ $# -lt 2 || $# -gt 3 ]]; then
    echo 'usage: bash tools/rebuild_native.sh [--seed|--upgrade] OPERA_OR_SEED NEW_DIRECTORY [-O0|-O1|-O2|-O3]' >&2
    exit 2
fi
initial=$1
out=$2
level=${3:--O1}
case "$level" in -O[0-3]) ;; *) echo 'expected -O0 through -O3' >&2; exit 2 ;; esac
case "$(uname -sm)" in
    'Darwin arm64') target=macos-arm64; other=linux-x64; checksum=(shasum -a 256) ;;
    'Linux x86_64') target=linux-x64; other=macos-arm64; checksum=(sha256sum) ;;
    *) echo 'expected Apple Silicon or Linux x86-64' >&2; exit 2 ;;
esac
test -f "$initial"
if [[ $initial != */* ]]; then initial=./$initial; fi
if [[ $mode != seed ]]; then test -x "$initial"; fi
mkdir -p -- "$(dirname "$out")"
mkdir -- "$out"
out=$(cd -- "$out" && pwd)
work=$(mktemp -d "$out/stages.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT

# The shell supplies paths. The SATOR program interprets the manifest,
# resolves names, orders the native modules and packs the runtime bytes.
assemble_source() {
    local dest=$1 templates=$2
    shift 2
    PATH= "$@" pack opera/modules opera/c/*.c opera/swift/*.swift opera/runtime/* \
        opera/fpu64.v opera/rtl64.v -o "$templates"
    PATH= "$@" join opera/modules opera/*.sator opera/native/*.sator "$templates" -o "$dest"
}

sources=(opera/text.sator tools/assemble.sator)
if [[ $mode == seed ]]; then
    # The tiny seed accepts one source. Use the same LF separator as OPERA.
    { cat opera/text.sator; echo; cat tools/assemble.sator; } > "$work/assemble.sator"
    if [[ $target == macos-arm64 ]]; then
        cache=${SWIFT_MODULECACHE_PATH:-$work/modules}
        swiftc -warnings-as-errors -O -module-cache-path "$cache" tools/apple.swift opera/swift/Files.swift -o "$work/apple"
        PATH= "$work/apple" "$initial" compile compile "$work/assemble.sator" -o "$work/assemble.wasm"
        assemble_source "$work/source" "$work/templates" "$work/apple" "$work/assemble.wasm" --native
        PATH= "$work/apple" "$initial" compile compile_large opera/compiler.sator -o "$work/large.wasm"
        PATH= "$work/apple" "$work/large.wasm" compile_large compile "$work/source" -o "$work/initial.wasm"
        stage_zero=("$work/apple" "$work/initial.wasm" --native)
    else
        node=$(command -v node)
        PATH= "$node" tools/opera.mjs "$initial" "$work/assemble.sator" -o "$work/assemble.wasm"
        assemble_source "$work/source" "$work/templates" "$node" tools/native.mjs "$work/assemble.wasm"
        PATH= "$node" tools/native.mjs --seed "$initial" "$work/source" -o "$work/initial.wasm"
        stage_zero=("$node" tools/native.mjs "$work/initial.wasm")
    fi
else
    stage_zero=("$initial")
    PATH= "$initial" bootstrap "${sources[@]}" --target "$target" "$level" -o "$work/assemble"
    assemble_source "$work/source" "$work/templates" "$work/assemble"
    first_assembler="$work/assemble"
    if [[ $mode == upgrade ]]; then
        # The previous revision may use a different code generator.
        # Start all three equality checks with the current generator.
        PATH= "$initial" bootstrap "$work/source" --target "$target" "$level" -o "$work/bridge"
        stage_zero=("$work/bridge")
        first_assembler="$work/current"
        PATH= "$work/bridge" bootstrap "${sources[@]}" --target "$target" "$level" -o "$first_assembler"
    fi
fi

PATH= "${stage_zero[@]}" bootstrap "$work/source" --target "$target" "$level" -o "$work/one"
PATH= "$work/one" bootstrap "${sources[@]}" --target "$target" "$level" -o "$work/again"
assemble_source "$out/opera.sator" "$work/second.templates" "$work/again"
cmp "$work/source" "$out/opera.sator"
cmp "$work/templates" "$work/second.templates"
PATH= "$work/again" emit opera/modules opera/c/*.c opera/swift/*.swift opera/runtime/* \
    opera/fpu64.v opera/rtl64.v -o "$out/targets.sator"
PATH= "$work/again" self "$out/targets.sator" opera/*.sator opera/native/*.sator \
    opera/runtime/*.sator -o "$work/only-sator"
cmp "$work/only-sator" "$out/opera.sator"
PATH= "$work/one" bootstrap "$out/opera.sator" --target "$target" "$level" -o "$work/two"
PATH= "$work/two" bootstrap "$out/opera.sator" --target "$target" "$level" -o "$out/opera"
cmp "$work/one" "$work/two"
cmp "$work/two" "$out/opera"
if [[ $target == macos-arm64 ]]; then
    codesign --verify --strict "$work/one"
    codesign --verify --strict "$out/opera"
fi

# Close the loop through both Wasm compilers and the program that produced
# the source. Compare target writers across the bootstrap boundary too.
PATH= "$out/opera" bootstrap opera/compiler.sator --target wasm -o "$out/seed.wasm"
PATH= "$out/opera" bootstrap "$out/opera.sator" --target wasm -o "$out/opera.wasm"
if [[ $mode == seed ]]; then
    cmp "$initial" "$out/seed.wasm"
    cmp "$work/initial.wasm" "$out/opera.wasm"
    PATH= "$out/opera" bootstrap "${sources[@]}" --target wasm -o "$work/again.wasm"
    cmp "$work/assemble.wasm" "$work/again.wasm"
else
    cmp "$first_assembler" "$work/again"
    PATH= "$work/one" bootstrap "$work/source" --target wasm -o "$work/initial.wasm"
    cmp "$work/initial.wasm" "$out/opera.wasm"
fi
for pair in "$other=opera-$other" windows-x64=opera-windows-x64.exe swift=opera.swift c=opera.c; do
    kind=${pair%%=*}
    file=${pair#*=}
    PATH= "${stage_zero[@]}" bootstrap "$work/source" --target "$kind" "$level" -o "$work/$file"
    PATH= "$out/opera" bootstrap "$out/opera.sator" --target "$kind" "$level" -o "$out/$file"
    cmp "$work/$file" "$out/$file"
done
[[ $(PATH= "$out/opera" run examples/soma.sator) == 42 ]]
(cd "$out" && "${checksum[@]}" seed.wasm opera.sator opera.wasm opera "opera-$other" \
    opera-windows-x64.exe opera.swift opera.c targets.sator > SHA256SUMS && "${checksum[@]}" -c SHA256SUMS)
echo "OPERA $level for $target in $out"
