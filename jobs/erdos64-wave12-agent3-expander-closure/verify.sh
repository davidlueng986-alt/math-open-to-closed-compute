#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
JOB_DIR="$REPO_ROOT/jobs/erdos64-wave12-agent3-expander-closure"
OUT_DIR="$REPO_ROOT/out"
mkdir -p "$OUT_DIR"

git config --global --add safe.directory '*' || true
git -C "$REPO_ROOT" rev-parse HEAD | tee "$OUT_DIR/source_commit.txt"

# Locate prebuilt Mathlib Lake workspace inside the Lean container
LAKE_DIR=""
for cand in /opt/mathlib /opt/lean /opt/lean-project /opt/project /workspace /root/mathlib; do
  if [ -f "$cand/lakefile.toml" ] || [ -f "$cand/lakefile.lean" ]; then
    LAKE_DIR="$cand"
    break
  fi
done
if [ -z "$LAKE_DIR" ]; then
  LAKE_FILE="$(find /opt /workspace /root -maxdepth 3 \( -name lakefile.toml -o -name lakefile.lean \) 2>/dev/null | head -n 1 || true)"
  if [ -n "$LAKE_FILE" ]; then
    LAKE_DIR="$(dirname "$LAKE_FILE")"
  fi
fi

if [ -z "$LAKE_DIR" ]; then
  echo "ERROR: Could not locate Mathlib Lake workspace in container" >&2
  exit 1
fi
echo "Using Lake workspace: $LAKE_DIR"

if [ -d "$LAKE_DIR/.lake/packages/mathlib/.git" ]; then
  git -C "$LAKE_DIR/.lake/packages/mathlib" rev-parse HEAD | tee "$OUT_DIR/mathlib_commit.txt"
else
  echo "unknown" | tee "$OUT_DIR/mathlib_commit.txt"
fi

lean --version | tee "$OUT_DIR/lean_version.txt"

(
  cd "$LAKE_DIR"
  lake env lean -DwarningAsError=true "$JOB_DIR/Wave12Agent3ExpanderClosure.lean"
) | tee "$OUT_DIR/axioms.log"

python3 "$JOB_DIR/audit.py" "$JOB_DIR/Wave12Agent3ExpanderClosure.lean" "$OUT_DIR/axioms.log" "$OUT_DIR"
