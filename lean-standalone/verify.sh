#!/bin/sh
# Build all six core modules and Solution from source against the pinned,
# prebuilt Mathlib tree. No project-local compiled output is used.
# Set REPLAY=1 to run leanchecker and EXTERNAL=1 to stream through con-ron.
set -eu
cd "$(dirname "$0")"
packages=${1:-.lake/packages}
if [ ! -f "$packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Meromorphic/NormalForm.olean" ]; then
  echo "Build or fetch the Mathlib v4.35.0 cache first. See README.md." >&2
  exit 1
fi
expected=56a005855ea17e0b0958f73ec801ae140b0a1679
if [ -e "$packages/mathlib/.git" ] && [ "$(git -C "$packages/mathlib" rev-parse HEAD)" != "$expected" ]; then
  echo "Mathlib revision mismatch" >&2
  exit 1
fi
build=$(mktemp -d "${TMPDIR:-/tmp}/gundersen8.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
paths="$build"
for dir in "$packages"/*/.lake/build/lib/lean; do
  if [ -d "$dir" ]; then paths="$paths:$dir"; fi
done
export LEAN_PATH="$paths"
lean --version >&2
set -- Octic Doubling LocalCurve Continuation CurveFunctions Gundersen Solution
for m in "$@"; do
  echo "Checking $m" >&2
  lean -DwarningAsError=true -o "$build/$m.olean" "$m.lean"
done
if [ "${REPLAY:-0}" = 1 ]; then
  leanchecker --verbose "$@" >&2
fi

# Optional second checker. Stream the export without saving it to disk.
if [ "${EXTERNAL:-0}" = 1 ]; then
  export PATH="$(lean --print-prefix)/bin:$PATH"
  bash -euo pipefail -c '
    leanexport Gundersen -- Gundersen.meromorphic_eight Gundersen.meromorphic_eight_regular_witness |
    python3 -EB audit_export.py Gundersen.meromorphic_eight Gundersen.meromorphic_eight_regular_witness |
    con-ron --verified --jobs=1 /dev/stdin
  ' >&2
fi
