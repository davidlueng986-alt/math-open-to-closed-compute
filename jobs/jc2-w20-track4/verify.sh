#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
lean --version

echo "=== 1. Checking zero forbidden proof-hole tokens ==="
if grep -En '\b(sorry|admit|axiom)\b' JC2Wave20Track4.lean; then
  echo "ERROR: Forbidden token found in JC2Wave20Track4.lean"
  exit 1
fi

echo "=== 2. Compiling JC2Wave20Track4.lean ==="
lean -DwarningAsError=true JC2Wave20Track4.lean

echo "=== ALL WAVE 20 TRACK 4 LEAN 4.36.0 CHECKS PASSED ==="
