#!/usr/bin/env bash
set -euo pipefail

JOB_DIR="jobs/erdos64-wave16-agent4-expander-step2"
OUT_DIR="out"
mkdir -p "$OUT_DIR"

COMMIT_SHA="$(git rev-parse HEAD 2>/dev/null || echo unknown)"
echo "$COMMIT_SHA"

LAKE_DIR="/opt/mathlib4"
echo "Using Lake workspace: $LAKE_DIR"
LEAN_VER="$(lake --dir="$LAKE_DIR" env lean --version)"
echo "$LEAN_VER"

lake --dir="$LAKE_DIR" env lean -DwarningAsError=true \
  "$JOB_DIR/Wave16Agent4ExpanderStep2.lean" 2>&1 | tee "$OUT_DIR/lean_output.txt"

python3 "$JOB_DIR/audit.py" \
  --lean-file "$JOB_DIR/Wave16Agent4ExpanderStep2.lean" \
  --log-file "$OUT_DIR/lean_output.txt" \
  --commit "$COMMIT_SHA" \
  --lean-version "$LEAN_VER" \
  --out "$OUT_DIR/audit.json"
