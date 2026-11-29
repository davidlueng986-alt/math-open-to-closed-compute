#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$PWD"
OUT_DIR="$REPO_ROOT/out"
mkdir -p "$OUT_DIR"

lean --version | tee "$OUT_DIR/lean_version.txt"

LAKE_FILE=$(find /opt /workspace /root /home -maxdepth 3 \( -name 'lakefile.toml' -o -name 'lakefile.lean' \) 2>/dev/null | head -n 1 || true)
if [ -z "$LAKE_FILE" ]; then
  echo "ERROR: Could not locate prebuilt Mathlib lakefile in container" >&2
  exit 1
fi
LAKE_DIR=$(dirname "$LAKE_FILE")
echo "Using LAKE_DIR=$LAKE_DIR"

(
  cd "$LAKE_DIR"
  lake env lean "$REPO_ROOT/jobs/jc2-wave5-2adic/Height4TwoAdicClosure.lean"
) | tee "$OUT_DIR/lean_output.txt"

python3 "$REPO_ROOT/jobs/jc2-wave5-2adic/audit.py" \
  "$REPO_ROOT/jobs/jc2-wave5-2adic/Height4TwoAdicClosure.lean" \
  "$OUT_DIR/lean_output.txt" | tee "$OUT_DIR/audit.json"
