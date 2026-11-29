#!/usr/bin/env bash
set -euo pipefail

git config --global --add safe.directory "$(pwd)"
git config --global --add safe.directory /opt/mathlib4

JOB_DIR="jobs/erdos64-wave17-agent2-modp-breaker"
LEAN_FILE="${JOB_DIR}/Wave17Agent2ModPBreaker.lean"
OUT_DIR="out"
mkdir -p "${OUT_DIR}"

git rev-parse HEAD
echo "Using Lake workspace: /opt/mathlib4"
git -C /opt/mathlib4 rev-parse HEAD
lean --version

# 1. Compile with -DwarningAsError=true inside /opt/mathlib4
(cd /opt/mathlib4 && lake env lean -DwarningAsError=true "${OLDPWD}/${LEAN_FILE}")

# 2. Axiom & sorry audit
python3 "${JOB_DIR}/audit.py" "${LEAN_FILE}" "${OUT_DIR}"
