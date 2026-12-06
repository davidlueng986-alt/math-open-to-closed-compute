#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LOG_FILE="/tmp/waves1_13_lean.log"
: > "${LOG_FILE}"

echo "=== Lean version ==="
cd /opt/mathlib4
lake env lean --version

for f in \
  Wave1AuditCore.lean \
  Wave2AuditCore.lean \
  Wave3AuditCore.lean \
  Wave4AuditCore.lean \
  Wave5AuditCore.lean \
  Wave6AuditCore.lean \
  Wave7AuditCore.lean \
  Wave8AuditCore.lean \
  Wave9AuditCore.lean \
  Wave10AuditCore.lean \
  Wave11AuditCore.lean \
  Wave12AuditCore.lean \
  Wave13AuditCore.lean; do
  echo "=== Compiling ${f} with -DwarningAsError=true ==="
  lake env lean -DwarningAsError=true "${SCRIPT_DIR}/${f}" 2>&1 | tee -a "${LOG_FILE}"
done

echo "=== Running axiom & forbidden-token audit ==="
python3 "${SCRIPT_DIR}/audit.py" "${SCRIPT_DIR}" "${LOG_FILE}"
