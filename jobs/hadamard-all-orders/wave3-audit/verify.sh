#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_FILE="$DIR/HadamardWave3Audit.lean"

echo "=== Step 1: Static source audit ==="
python3 "$DIR/audit.py" "$LEAN_FILE"

echo "=== Step 2: Lean 4.36.0 compilation (-DwarningAsError=true) ==="
cp "$LEAN_FILE" /opt/mathlib4/HadamardWave3Audit.lean
cd /opt/mathlib4
set +e
OUT="$(lake env lean -DwarningAsError=true HadamardWave3Audit.lean 2>&1)"
RC=$?
set -e
echo "$OUT"
if [ "$RC" -ne 0 ]; then
  echo "Lean compilation failed with exit code $RC"
  exit "$RC"
fi

echo "=== Step 3: Axiom whitelist verification ==="
python3 - "$OUT" <<'PY'
import re, sys
text = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
matches = list(re.finditer(r"'(HadamardWave3Audit\.[^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text, re.S))
if len(matches) < 11:
    print(f"Expected >= 11 axiom reports, got {len(matches)}")
    sys.exit(1)
for m in matches:
    name = m.group(1)
    ax_str = m.group(2) or ""
    axioms = {x.strip() for x in ax_str.split(",") if x.strip()}
    bad = axioms - allowed
    if bad:
        print(f"DISALLOWED AXIOMS {bad} in {name}")
        sys.exit(1)
print(f"AXIOM AUDIT PASSED: {len(matches)}/11 theorems use only standard axioms.")
PY
