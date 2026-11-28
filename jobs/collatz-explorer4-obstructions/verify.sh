#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo "=== Checking Lean 4 formalization ==="
lean --version
lean CollatzDisproofObstructions.lean 2>&1 | tee lean_check.log
python3 audit_lean.py
echo "=== Running exact zero-float Python verification ==="
python3 verify_obstructions.py
