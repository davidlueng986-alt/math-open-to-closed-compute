#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(pwd)"
JOB_DIR="$ROOT_DIR/jobs/erdos64-wave15-agent1-petersen-2factor"
OUT_DIR="$ROOT_DIR/out"
mkdir -p "$OUT_DIR"

git config --global --add safe.directory "$ROOT_DIR" || true
SOURCE_COMMIT="$(git rev-parse HEAD 2>/dev/null || echo unknown)"
echo "$SOURCE_COMMIT" > "$OUT_DIR/source_commit.txt"
echo "$SOURCE_COMMIT"

LAKE_DIR="/opt/mathlib4"
echo "Using Lake workspace: $LAKE_DIR"
MATHLIB_COMMIT="$(git -C "$LAKE_DIR" rev-parse HEAD 2>/dev/null || echo unknown)"
echo "$MATHLIB_COMMIT" > "$OUT_DIR/mathlib_commit.txt"
echo "$MATHLIB_COMMIT"

LEAN_VERSION="$(cd "$LAKE_DIR" && lake env lean --version)"
echo "$LEAN_VERSION" > "$OUT_DIR/lean_version.txt"
echo "$LEAN_VERSION"

LEAN_FILE="$JOB_DIR/Wave15Agent1Petersen2Factor.lean"
(cd "$LAKE_DIR" && lake env lean -DwarningAsError=true "$LEAN_FILE") | tee "$OUT_DIR/lean.log"

python3 "$JOB_DIR/audit.py" "$LEAN_FILE" "$OUT_DIR/lean.log" "$OUT_DIR/audit_report.json" \
  "$SOURCE_COMMIT" "$LEAN_VERSION" "$MATHLIB_COMMIT"
cat "$OUT_DIR/audit_report.json"
