#!/usr/bin/env bash
set -euo pipefail

mkdir -p out
lean --version
git rev-parse HEAD
sha256sum jobs/goldbach-sieve-barrier/GoldbachSieveBarrier.lean jobs/goldbach-sieve-barrier/verify_goldbach_sieve.py

# Locate the prebuilt Mathlib project in the container
LAKE_DIR=""
for d in /opt/mathlib /opt/mathlib-project /opt/lean-project /opt/lean /workspace; do
  if [ -f "$d/lakefile.lean" ] || [ -f "$d/lakefile.toml" ]; then
    LAKE_DIR="$d"
    break
  fi
done
if [ -z "$LAKE_DIR" ]; then
  LAKE_FILE=$(find /opt /root /home -maxdepth 4 \( -name "lakefile.lean" -o -name "lakefile.toml" \) 2>/dev/null | head -n 1 || true)
  if [ -n "$LAKE_FILE" ]; then
    LAKE_DIR=$(dirname "$LAKE_FILE")
  fi
fi

echo "Using LAKE_DIR=${LAKE_DIR:-<direct>}"
TARGET="$(pwd)/jobs/goldbach-sieve-barrier/GoldbachSieveBarrier.lean"

if [ -n "$LAKE_DIR" ]; then
  (cd "$LAKE_DIR" && lake env lean "$TARGET") | tee out/lean.log
else
  lean "$TARGET" | tee out/lean.log
fi

if grep -q "sorryAx" out/lean.log; then
  echo "FAIL: sorryAx detected in axiom audit"
  exit 1
fi
if grep -E "depends on axioms:" out/lean.log | grep -vE "^'[^']+' depends on axioms: \[(propext|Classical\.choice|Quot\.sound|, )+\]$"; then
  echo "FAIL: non-standard axiom detected"
  exit 1
fi
echo "PASS: Lean 4.36.0 kernel verification & standard-axioms-only audit succeeded"

python3 jobs/goldbach-sieve-barrier/verify_goldbach_sieve.py out/results.json
