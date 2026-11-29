#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
JOB_DIR="$REPO_ROOT/jobs/erdos64-wave12-agent3-expander-closure"
OUT_DIR="$REPO_ROOT/out"
mkdir -p "$OUT_DIR"

git config --global --add safe.directory '*' || true
git -C "$REPO_ROOT" rev-parse HEAD | tee "$OUT_DIR/source_commit.txt"

LAKE_DIR="/opt/mathlib4"
if [ ! -f "$LAKE_DIR/lakefile.lean" ] && [ ! -f "$LAKE_DIR/lakefile.toml" ]; then
  LAKE_FILE="$(find /opt -maxdepth 2 \( -name lakefile.toml -o -name lakefile.lean \) 2>/dev/null | head -n 1 || true)"
  LAKE_DIR="$(dirname "$LAKE_FILE")"
fi
echo "Using Lake workspace: $LAKE_DIR"

if [ -d "$LAKE_DIR/.git" ]; then
  git -C "$LAKE_DIR" rev-parse HEAD | tee "$OUT_DIR/mathlib_commit.txt"
else
  echo "unknown" | tee "$OUT_DIR/mathlib_commit.txt"
fi

lean --version | tee "$OUT_DIR/lean_version.txt"

(
  cd "$LAKE_DIR"
  lake env lean -DwarningAsError=true "$JOB_DIR/Wave12Agent3ExpanderClosure.lean"
) | tee "$OUT_DIR/axioms.log"

python3 "$JOB_DIR/audit.py" "$JOB_DIR/Wave12Agent3ExpanderClosure.lean" "$OUT_DIR/axioms.log" "$OUT_DIR"
