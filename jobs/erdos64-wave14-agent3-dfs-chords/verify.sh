#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(pwd)"
JOB_DIR="${ROOT_DIR}/jobs/erdos64-wave14-agent3-dfs-chords"
OUT_DIR="${ROOT_DIR}/out"
mkdir -p "${OUT_DIR}"

git config --global --add safe.directory "${ROOT_DIR}" || true
SRC_COMMIT="$(git -c safe.directory='*' rev-parse HEAD)"
echo "${SRC_COMMIT}" | tee "${OUT_DIR}/source_commit.txt"

LAKE_WS="/opt/mathlib4"
echo "Using Lake workspace: ${LAKE_WS}"

LEAN_VER="$(cd "${LAKE_WS}" && lake env lean --version)"
echo "${LEAN_VER}" | tee "${OUT_DIR}/lean_version.txt"

(cd "${LAKE_WS}" && lake env lean -DwarningAsError=true "${JOB_DIR}/Wave14Agent3DFSChords.lean") \
  2>&1 | tee "${OUT_DIR}/lean_output.txt"

python3 "${JOB_DIR}/audit.py" \
  --lean-file "${JOB_DIR}/Wave14Agent3DFSChords.lean" \
  --lean-output "${OUT_DIR}/lean_output.txt" \
  --source-commit "${SRC_COMMIT}" \
  --lean-version "${LEAN_VER}" \
  --out-json "${OUT_DIR}/audit_report.json"
