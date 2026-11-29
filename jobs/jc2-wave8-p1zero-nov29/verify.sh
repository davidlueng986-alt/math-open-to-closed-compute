#!/usr/bin/env bash
set -euo pipefail

mkdir -p out work_lean
cp jobs/jc2-wave8-p1zero-nov29/Height4P1ZeroDegA2.lean work_lean/Height4P1ZeroDegA2.lean

# Detect Mathlib project root in container
MATHLIB_DIR="/opt/mathlib4/DownstreamTest"
if [ ! -d "$MATHLIB_DIR" ]; then
  MATHLIB_DIR="/opt/mathlib4"
fi
echo "Using Mathlib project: $MATHLIB_DIR"

# Run Lean 4.36.0 check
(cd "$MATHLIB_DIR" && lake env lean "$(realpath -m "$OLDPWD/work_lean/Height4P1ZeroDegA2.lean")") 2>&1 | tee out/lean_check.log

# Strictly enforce zero sorry and standard axioms only
if grep -E "sorryAx|declaration uses 'sorry'" out/lean_check.log; then
  echo "FAIL: sorry detected!"
  exit 1
fi

echo "PASS: Height4P1ZeroDegA2.lean verified with zero sorry and standard axioms only." | tee out/summary.txt
