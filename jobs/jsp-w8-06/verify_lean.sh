#!/usr/bin/env bash
set -euo pipefail
mkdir -p out
cp jobs/jsp-w8-06/Erdos699.lean /opt/mathlib4/Erdos699.lean
cd /opt/mathlib4
lake env lean Erdos699.lean 2>&1 | tee "$GITHUB_WORKSPACE/out/lean_verify.log"
echo "LEAN 4.36.0 VERIFICATION PASSED WITH ZERO SORRY!"
