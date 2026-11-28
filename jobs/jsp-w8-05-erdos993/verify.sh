#!/usr/bin/env bash
set -euo pipefail

echo "=== Lean 4 Environment ==="
lean --version
LAKE_DIR="/opt/mathlib4"
echo "Using LAKE_DIR=${LAKE_DIR}"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_FILE="${SCRIPT_DIR}/Erdos993Structural.lean"

echo "=== Static Zero-Sorry / Zero-Axiom / Zero-native_decide Audit ==="
python3 - "${LEAN_FILE}" << 'EOF'
import re, sys

path = sys.argv[1]
text = open(path, encoding="utf-8").read()
# Strip comments
text_no_block = re.sub(r'/-.*?-/', '', text, flags=re.S)
text_clean = re.sub(r'--.*', '', text_no_block)

forbidden = ['sorry', 'admit', 'axiom', 'native_decide', 'unsafe']
for tok in forbidden:
    if re.search(rf'\b{tok}\b', text_clean):
        print(f"AUDIT FAILED: found forbidden token '{tok}' in {path}")
        sys.exit(1)

print("AUDIT PASSED: zero sorry, zero admit, zero axiom, zero native_decide, zero unsafe.")
EOF

echo "=== Compiling Erdos993Structural.lean with Lean 4.36.0 + Mathlib ==="
(cd "${LAKE_DIR}" && lake env lean "${LEAN_FILE}")
echo "=== GREEN: Erdos993Structural.lean compiled cleanly! ==="
