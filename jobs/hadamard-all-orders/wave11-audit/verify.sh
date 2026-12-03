#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMP_OUT="$(mktemp)"
trap 'rm -f "${TMP_OUT}"' EXIT

echo "=== Lean version ==="
lean --version

echo "=== Compiling HadamardWave11Audit.lean with -DwarningAsError=true ==="
lean -DwarningAsError=true "${DIR}/HadamardWave11Audit.lean" 2>&1 | tee "${TMP_OUT}"

echo "=== Running axiom & forbidden-token audit ==="
python3 "${DIR}/audit.py" < "${TMP_OUT}"
