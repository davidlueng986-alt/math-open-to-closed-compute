#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

echo "=== JACOBIAN-C2 Cumulative Lean 4.36.0 Audit Core ==="
lean --version

shopt -s nullglob
LEAN_FILES=("${SCRIPT_DIR}"/*.lean)
shopt -u nullglob

if [ "${#LEAN_FILES[@]}" -eq 0 ]; then
  echo "ERROR: No .lean files found in ${SCRIPT_DIR}" >&2
  exit 1
fi

COMBINED_OUT="$(mktemp)"
trap 'rm -f "${COMBINED_OUT}"' EXIT

for f in "${LEAN_FILES[@]}"; do
  echo "--- Checking $(basename "${f}") ---"
  lean -DwarningAsError=true "${f}" | tee -a "${COMBINED_OUT}"
done

python3 "${SCRIPT_DIR}/audit.py" "${SCRIPT_DIR}" < "${COMBINED_OUT}"
