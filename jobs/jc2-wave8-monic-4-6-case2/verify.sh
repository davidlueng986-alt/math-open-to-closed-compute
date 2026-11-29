#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
echo "=== Lean version ==="
lake --dir /opt/mathlib4 env lean --version

echo "=== Checking Monic46Case2Closure.lean ==="
lake --dir /opt/mathlib4 env lean Monic46Case2Closure.lean 2>&1 | tee lean_check.log

if grep -E "warning:|sorry" lean_check.log; then
  echo "ERROR: Found warning or sorry in Lean output!"
  exit 1
fi

echo "=== Axiom audit ==="
grep -A 2 "depends on axioms" lean_check.log || true
echo "ALL CHECKS PASSED!"
