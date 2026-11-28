#!/usr/bin/env bash
set -euo pipefail

JOB_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORK_DIR="$(mktemp -d)"
trap 'rm -rf "$WORK_DIR"' EXIT

cp "$JOB_DIR/ConsecutiveBridgeBeyond135.lean" "$WORK_DIR/ConsecutiveBridgeBeyond135.lean"

cd /opt/mathlib4
echo "=== Lean version ==="
lean --version
echo "=== Compiling ConsecutiveBridgeBeyond135.lean with -DwarningAsError=true ==="
lake env lean --root="$WORK_DIR" -DwarningAsError=true \
  -o "$WORK_DIR/ConsecutiveBridgeBeyond135.olean" \
  "$WORK_DIR/ConsecutiveBridgeBeyond135.lean" 2>&1 | tee "$WORK_DIR/lean.log"

echo "=== Running axiom & hygiene audit ==="
python3 "$JOB_DIR/audit.py" \
  "$WORK_DIR/ConsecutiveBridgeBeyond135.lean" \
  "$WORK_DIR/lean.log"
