#!/usr/bin/env bash
set -euo pipefail

JOB_DIR="$(cd "$(dirname "$0")" && pwd)"
OUT_DIR="${JOB_DIR}/out"
mkdir -p "${OUT_DIR}" out

echo "=== Toolchain Info ==="
lean --version
lake --version

if [ -d "/opt/mathlib4" ] && [ -f "/opt/mathlib4/lakefile.lean" -o -f "/opt/mathlib4/lakefile.toml" ]; then
  LAKE_DIR="/opt/mathlib4"
else
  echo "ERROR: /opt/mathlib4 not found"
  exit 1
fi
echo "Using LAKE_DIR=${LAKE_DIR}"

echo "=== Compiling Height4TwoAdicClosure.lean ==="
(cd "${LAKE_DIR}" && lake env lean "${JOB_DIR}/Height4TwoAdicClosure.lean") 2>&1 | tee "${OUT_DIR}/lean_output.txt"

echo "=== Running Zero-Sorry & Axiom Audit ==="
python3 "${JOB_DIR}/audit.py" "${JOB_DIR}/Height4TwoAdicClosure.lean" "${OUT_DIR}/lean_output.txt" | tee "${OUT_DIR}/audit_report.json"
cp "${OUT_DIR}/lean_output.txt" "${OUT_DIR}/audit_report.json" out/
