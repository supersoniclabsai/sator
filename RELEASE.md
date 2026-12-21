# SATOR release guide

Download an archive and `SHA256SUMS` from the same [GitHub release](https://github.com/supersoniclabsai/sator/releases). Compare the archive's SHA-256 with its entry in that file using `sha256sum` on Linux, `shasum -a 256` on macOS or `Get-FileHash -Algorithm SHA256` in PowerShell.

| Archive suffix | Host | How OPERA rebuilds itself |
| --- | --- | --- |
| `linux-x64.tar.gz` | Linux x86-64 with glibc | ELF |
| `windows-x64.zip` | Windows x64 | PE |
| `macos-arm64.tar.gz` | Apple Silicon | Mach-O |
| `macos-x64.tar.gz` | Intel Mac | C11 and Clang |
| `wasm.zip` | Node.js | WebAssembly |

## Native tools

Extract the archive, add its `bin` directory to your `PATH` and run these commands from the extracted directory. Both runs print `42`.

```sh
sator --version
sator run examples/soma.sator
opera-native run examples/soma.sator
```

Use `sator` for projects, `arepo` for packages, `opera` for compilation and `tenet` for proof checking. Some commands invoke external tools. Install Git for GitHub packages, the Lean version in `lean-toolchain` for proofs and Rust for builds that generate Rust source. Intel Mac builds use the Xcode command line tools.

`opera-native` is the self-hosted compiler for the standalone dialect. It defaults to Linux x64 output on every host. To reproduce the compiler on Apple Silicon, choose a fresh output path and run

```sh
opera-native bootstrap opera.sator --target macos-arm64 -o next
cmp bin/opera-native next
```

Substitute `linux-x64` on Linux or `windows-x64` and `next.exe` on Windows. On Intel Macs, emit `--target c -o next.c` and run `clang -std=c11 -O2 next.c -o next`. The release compares three generations of native bytes or, on Intel Macs, three generations of C source.

## Portable OPERA

The Wasm archive contains the standalone compiler, its small seed, the Node.js launchers, the SATOR sources and generated C and Swift versions. From the extracted directory, run

```sh
node tools/native.mjs opera.wasm run examples/soma.sator
node tools/native.mjs --seed seed.wasm opera.sator -o next.wasm
cmp opera.wasm next.wasm
```

The first command prints `42`. The last checks that the regenerated module is identical. See the [native guide](https://github.com/supersoniclabsai/sator/blob/main/opera/README.md#rebuild-from-sator-files-only) for rebuilding from the individual modules and `targets.sator`.
