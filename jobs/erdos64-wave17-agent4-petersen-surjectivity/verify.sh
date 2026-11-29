#!/usr/bin/env bash
set -euo pipefail

JOB_DIR="jobs/erdos64-wave17-agent4-petersen-surjectivity"
LEAN_FILE="${JOB_DIR}/Wave17Agent4PetersenSurjectivity.lean"
OUT_DIR="out"
mkdir -p "${OUT_DIR}"

git config --global --add safe.directory '*' || true
git rev-parse HEAD | tee "${OUT_DIR}/source_commit.txt"

LAKE_DIR="/opt/mathlib4"
echo "Using Lake workspace: ${LAKE_DIR}"
git -C "${LAKE_DIR}" rev-parse HEAD | tee "${OUT_DIR}/mathlib_commit.txt"

(cd "${LAKE_DIR}" && lake env lean --version) | tee "${OUT_DIR}/lean_version.txt"

ABS_LEAN="$(pwd)/${LEAN_FILE}"
(cd "${LAKE_DIR}" && lake env lean -DwarningAsError=true "${ABS_LEAN}") 2>&1 | tee "${OUT_DIR}/lean_output.txt"

python3 "${JOB_DIR}/audit.py" \
  --lean-file "${LEAN_FILE}" \
  --lean-output "${OUT_DIR}/lean_output.txt" \
  --source-commit "$(cat "${OUT_DIR}/source_commit.txt")" \
  --lean-version "$(cat "${OUT_DIR}/lean_version.txt")" \
  --mathlib-commit "$(cat "${OUT_DIR}/mathlib_commit.txt")" \
  --out-json "${OUT_DIR}/audit.json"
