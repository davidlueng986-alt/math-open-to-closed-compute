#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
JOB_DIR="$REPO_ROOT/jobs/erdos64-wave13-agent3-adjuster-extraction"
OUT_DIR="$REPO_ROOT/out"
mkdir -p "$OUT_DIR"

git config --global --add safe.directory '*' || true
git -C "$REPO_ROOT" rev-parse HEAD | tee "$OUT_DIR/source_commit.txt"

LAKE_DIR="/opt/mathlib4"
echo "Using Lake workspace: $LAKE_DIR"
git -C "$LAKE_DIR" rev-parse HEAD | tee "$OUT_DIR/mathlib_commit.txt"
lean --version | tee "$OUT_DIR/lean_version.txt"

cd "$LAKE_DIR"
lake env lean -DwarningAsError=true "$JOB_DIR/Wave13Agent3AdjusterExtraction.lean" \
  | tee "$OUT_DIR/axioms_output.txt"

python3 "$JOB_DIR/audit.py" \
  "$JOB_DIR/Wave13Agent3AdjusterExtraction.lean" \
  "$OUT_DIR/axioms_output.txt" \
  "$OUT_DIR/source_commit.txt" \
  "$OUT_DIR/lean_version.txt" \
  "$OUT_DIR/mathlib_commit.txt" \
  | tee "$OUT_DIR/audit_report.json"
