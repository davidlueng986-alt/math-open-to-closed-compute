#!/usr/bin/env bash
set -euo pipefail
root="$(pwd)"
lean_file="$root/jobs/collatz-wave7-exp3/CollatzWave7Exp3LogDensity.lean"
py_file="$root/jobs/collatz-wave7-exp3/verify_collatz_wave7_exp3.py"
mkdir -p "$root/out"

echo "=== Step 1: Zero-Float Python Verification ==="
python3 "$py_file" 2>&1 | tee "$root/out/python-verify.log"

echo "=== Step 2: Lean 4 + Mathlib Kernel Verification ==="
cd /opt/mathlib4
lake env lean --version
git rev-parse HEAD
sha256sum "$lean_file"
lake env lean "$lean_file" 2>&1 | tee "$root/out/lean-verify.log"

echo "=== Step 3: Transitive Axiom & Sorry Audit ==="
python3 - "$root/out/lean-verify.log" <<'PY'
import re, sys, pathlib
s = pathlib.Path(sys.argv[1]).read_text()
assert 'sorryAx' not in s, "FAIL: sorryAx detected!"
axioms = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", s, re.S)
assert len(axioms) == 10, f"Expected 10 audited theorems, got {len(axioms)}: {axioms}"
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name, ax_str in axioms:
    ax_set = {x.strip() for x in ax_str.split(',') if x.strip()}
    assert ax_set <= allowed, f"Disallowed axioms on {name}: {ax_set - allowed}"
print(f"PASS: All {len(axioms)} theorems verified with standard axioms only (zero sorry).")
PY
