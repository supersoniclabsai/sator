#!/bin/bash
# Preserve the Apple Silicon seed command for existing build instructions.
set -euo pipefail
if [[ $# -lt 2 || $# -gt 3 || "$(uname -sm)" != 'Darwin arm64' ]]; then
    echo 'usage on Apple Silicon: bash tools/build_apple.sh SEED.wasm NEW_DIRECTORY [-O0|-O1|-O2|-O3]' >&2
    exit 2
fi
exec bash tools/rebuild_native.sh --seed "$@"
