#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(pwd)"
JOB_DIR="$REPO_ROOT/jobs/erdos64-wave16-agent3-cluster-internal"
OUT_DIR="$REPO_ROOT/out"
mkdir -p "$OUT_DIR"

git config --global --add safe.directory "$REPO_ROOT" || true
SRC_COMMIT="$(git rev-parse HEAD || echo unknown)"
echo "$SRC_COMMIT"

LAKE_DIR="/opt/mathlib4"
echo "Using Lake workspace: $LAKE_DIR"
MATHLIB_COMMIT="$(git -C "$LAKE_DIR" rev-parse HEAD || echo unknown)"
echo "$MATHLIB_COMMIT"

LEAN_VER="$(cd "$LAKE_DIR" && lake env lean --version)"
echo "$LEAN_VER"

cat > "$OUT_DIR/meta.json" <<EOF
{
  "source_commit": "$SRC_COMMIT",
  "lean_version": "$LEAN_VER",
  "mathlib_commit": "$MATHLIB_COMMIT"
}
EOF

(cd "$LAKE_DIR" && lake env lean -DwarningAsError=true "$JOB_DIR/Wave16Agent3ClusterInternal.lean") \
  2>&1 | tee "$OUT_DIR/lean_verify.log"

python3 "$JOB_DIR/audit.py" \
  "$JOB_DIR/Wave16Agent3ClusterInternal.lean" \
  "$OUT_DIR/lean_verify.log" \
  "$OUT_DIR/audit.json" \
  "$OUT_DIR/meta.json"
