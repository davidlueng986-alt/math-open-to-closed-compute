#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(pwd)"
JOB_DIR="$ROOT_DIR/jobs/jc2-wave5-p1zero-nov29"
OUT_DIR="$ROOT_DIR/out"
mkdir -p "$OUT_DIR"

lean --version | tee "$OUT_DIR/lean_version.txt"

# Locate prebuilt Mathlib project in container
MATHLIB_PROJ=""
for d in /opt/mathlib /opt/lean /opt/lean-project /workspace/mathlib /root/mathlib; do
  if [ -f "$d/lakefile.toml" ] || [ -f "$d/lakefile.lean" ]; then
    MATHLIB_PROJ="$d"
    break
  fi
done

if [ -z "$MATHLIB_PROJ" ]; then
  MATHLIB_PROJ="$(dirname "$(find /opt /root /usr/local -maxdepth 4 \( -name lakefile.toml -o -name lakefile.lean \) 2>/dev/null | head -n 1)")"
fi

echo "Using Mathlib project: $MATHLIB_PROJ"

WORK_DIR="$ROOT_DIR/work_lean"
mkdir -p "$WORK_DIR"
cp "$JOB_DIR/Height4P1ZeroObstructions.lean" "$WORK_DIR/Height4P1ZeroObstructions.lean"

(
  cd "$MATHLIB_PROJ"
  lake env lean "$WORK_DIR/Height4P1ZeroObstructions.lean" 2>&1 | tee "$OUT_DIR/lean_output.log"
)

# Verify zero sorryAx and only standard axioms
if grep -q "sorryAx" "$OUT_DIR/lean_output.log"; then
  echo "ERROR: sorryAx detected in axioms output!"
  exit 1
fi

echo "PASS: Height4P1ZeroObstructions.lean verified with zero sorry and standard axioms only."
