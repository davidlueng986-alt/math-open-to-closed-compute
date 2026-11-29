#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
lean --version

echo "=== 1. Checking zero sorry / zero custom axioms ==="
if grep -En '\b(sorry|admit|axiom)\b' GoldbachWave6SymmetricDSMV.lean; then
  echo "ERROR: Forbidden token found in GoldbachWave6SymmetricDSMV.lean"
  exit 1
fi

echo "=== 2. Compiling GoldbachWave6SymmetricDSMV.lean ==="
lean -DwarningAsError=true GoldbachWave6SymmetricDSMV.lean

echo "=== 3. Running exact-arithmetic control-system verifier ==="
python3 verify_controls.py

echo "=== ALL WAVE 6 VERIFICATION CHECKS PASSED ==="
