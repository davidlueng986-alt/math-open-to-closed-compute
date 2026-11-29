#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_FILE="${SCRIPT_DIR}/HadamardWave5Audit.lean"
LOG_FILE="/tmp/wave5_lean.log"

echo "=== Lean version ==="
cd /opt/mathlib4
lake env lean --version

echo "=== Compiling HadamardWave5Audit.lean with -DwarningAsError=true ==="
lake env lean -DwarningAsError=true "${LEAN_FILE}" 2>&1 | tee "${LOG_FILE}"

echo "=== Running axiom & sorry audit ==="
python3 "${SCRIPT_DIR}/audit.py" "${LEAN_FILE}" "${LOG_FILE}"
