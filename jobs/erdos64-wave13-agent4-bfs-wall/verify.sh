#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
JOB_DIR="$REPO_ROOT/jobs/erdos64-wave13-agent4-bfs-wall"
OUT_DIR="$REPO_ROOT/out"
mkdir -p "$OUT_DIR"

git config --global --add safe.directory "$REPO_ROOT" || true
git -C "$REPO_ROOT" rev-parse HEAD | tee "$OUT_DIR/source_commit.txt"

LAKE_DIR="/opt/mathlib4"
if [ ! -f "$LAKE_DIR/lakefile.toml" ] && [ ! -f "$LAKE_DIR/lakefile.lean" ]; then
  LAKE_FILE="$(find /opt /workspace /root -maxdepth 3 \( -name lakefile.toml -o -name lakefile.lean \) 2>/dev/null | head -n 1 || true)"
  if [ -n "$LAKE_FILE" ]; then
    LAKE_DIR="$(dirname "$LAKE_FILE")"
  fi
fi

if [ ! -d "$LAKE_DIR" ]; then
  echo "ERROR: Could not locate Mathlib Lake workspace in container" >&2
  exit 1
fi
echo "Using Lake workspace: $LAKE_DIR"

if [ -d "$LAKE_DIR/.lake/packages/mathlib/.git" ]; then
  git config --global --add safe.directory "$LAKE_DIR/.lake/packages/mathlib" || true
  git -C "$LAKE_DIR/.lake/packages/mathlib" rev-parse HEAD | tee "$OUT_DIR/mathlib_commit.txt"
else
  echo "unknown" | tee "$OUT_DIR/mathlib_commit.txt"
fi

lean --version | tee "$OUT_DIR/lean_version.txt"

(
  cd "$LAKE_DIR"
  lake env lean -DwarningAsError=true "$JOB_DIR/Wave13Agent4BFSWall.lean"
) | tee "$OUT_DIR/axioms.log"

python3 "$JOB_DIR/audit.py" "$JOB_DIR/Wave13Agent4BFSWall.lean" "$OUT_DIR/axioms.log" "$OUT_DIR"
