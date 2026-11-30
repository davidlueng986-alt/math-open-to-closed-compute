#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
lean --version

echo "=== 1. Checking zero forbidden proof-hole tokens ==="
if grep -En '\b(sorry|admit|axiom)\b' GoldbachWave10GRHBridge.lean; then
  echo "ERROR: Forbidden token found in GoldbachWave10GRHBridge.lean"
  exit 1
fi

echo "=== 2. Compiling GoldbachWave10GRHBridge.lean ==="
lean -DwarningAsError=true GoldbachWave10GRHBridge.lean

echo "=== 3. Running exact-arithmetic GRH bridge verifier ==="
python3 verify_grh_bridge.py

echo "=== ALL WAVE 10 GRH BRIDGE VERIFICATION CHECKS PASSED ==="
