#!/usr/bin/env bash
set -euo pipefail
ROOT="$(pwd)"
cd /opt/mathlib4
lake env lean -DwarningAsError=true "$ROOT/jobs/jsp569-w10/Erdos699Wave10.lean"
echo "LEAN 4.36.0 VERIFICATION PASSED WITH ZERO SORRY AND ZERO WARNINGS!"
