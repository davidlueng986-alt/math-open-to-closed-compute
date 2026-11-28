#!/usr/bin/env bash
set -euo pipefail
root="$(pwd)"
file="$root/jobs/goldbach-rtuple-frontier/GoldbachFrontier.lean"
pyfile="$root/jobs/goldbach-rtuple-frontier/verify_goldbach_identities.py"
mkdir -p "$root/out"
cd /opt/mathlib4
lake env lean --version
git rev-parse HEAD
sha256sum "$file" "$pyfile"
lake env lean "$file" 2>&1 | tee "$root/out/goldbach-frontier-lean.log"
python3 - "$root/out/goldbach-frontier-lean.log" <<'PY'
import re, sys, pathlib
s = pathlib.Path(sys.argv[1]).read_text()
assert 'sorryAx' not in s, "Found sorryAx!"
a = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", s, re.S)
assert len(a) == 9, f"Expected 9 axiom audits, got {len(a)}: {a}"
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name, vals in a:
    used = {x.strip() for x in vals.split(',') if x.strip()}
    assert used <= allowed, f"Unexpected axioms for {name}: {used}"
print("PASS 9 transitive axiom audits; standard axioms only:", [n for n, _ in a])
PY
python3 "$pyfile" | tee "$root/out/goldbach-identities.json"
