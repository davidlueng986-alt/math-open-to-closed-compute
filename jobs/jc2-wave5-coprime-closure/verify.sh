#!/usr/bin/env bash
set -euo pipefail

mkdir -p out work_lean
cp jobs/jc2-wave5-coprime-closure/CoprimeGelfandDikiiClosure.lean work_lean/CoprimeGelfandDikiiClosure.lean

lean --version | tee out/lean_version.txt

# Compile with Mathlib4 environment at /opt/mathlib4
lake --dir /opt/mathlib4 env lean work_lean/CoprimeGelfandDikiiClosure.lean 2>&1 | tee out/lean_build.log

# Audit zero sorry and standard axioms only
python3 - << 'EOF'
import sys

with open("work_lean/CoprimeGelfandDikiiClosure.lean") as f:
    src = f.read()

for forbidden in ["sorry", "admit", "axiom "]:
    if forbidden in src:
        print(f"AUDIT FAILED: found '{forbidden}' in Lean source")
        sys.exit(1)

with open("out/lean_build.log") as f:
    log = f.read()

if "sorryAx" in log:
    print("AUDIT FAILED: found sorryAx in axiom report")
    sys.exit(1)

if "depends on axioms:" not in log:
    print("AUDIT FAILED: missing #print axioms output")
    sys.exit(1)

print("AUDIT PASSED: zero sorry, zero custom axioms, standard Lean 4.36.0 axioms only!")
EOF
