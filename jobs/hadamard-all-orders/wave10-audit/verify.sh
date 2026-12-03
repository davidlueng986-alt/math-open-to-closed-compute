#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

echo "=== Lean version ==="
lean --version

echo "=== Compiling HadamardWave10Audit.lean with -DwarningAsError=true ==="
OUT="$(lean -DwarningAsError=true "${DIR}/HadamardWave10Audit.lean")"
printf "%s\n" "${OUT}"

echo "=== Running axiom & forbidden-token audit ==="
printf "%s\n" "${OUT}" | python3 "${DIR}/audit.py"
