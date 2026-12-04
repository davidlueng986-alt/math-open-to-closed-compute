#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMP_OUT="$(mktemp)"
trap 'rm -f "${TMP_OUT}"' EXIT

echo "=== Lean version ==="
lean --version

for f in Wave1AuditCore.lean Wave2AuditCore.lean Wave3AuditCore.lean Wave4AuditCore.lean Wave5AuditCore.lean Wave6AuditCore.lean Wave7AuditCore.lean Wave8AuditCore.lean Wave9AuditCore.lean Wave10AuditCore.lean Wave11AuditCore.lean; do
  echo "=== Compiling ${f} with -DwarningAsError=true ==="
  lean -DwarningAsError=true "${DIR}/${f}" 2>&1 | tee -a "${TMP_OUT}"
done

echo "=== Running axiom & forbidden-token audit ==="
python3 "${DIR}/audit.py" < "${TMP_OUT}"
