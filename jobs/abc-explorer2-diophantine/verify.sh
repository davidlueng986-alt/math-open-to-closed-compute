#!/usr/bin/env bash
set -euo pipefail

mkdir -p out
lean --version | tee out/lean-version.txt

LAKE_DIR=""
for cand in /opt/mathlib4 /opt/lean-project /workspace/mathlib4; do
  if [ -d "$cand" ]; then
    LAKE_DIR="$cand"
    break
  fi
done
echo "Detected LAKE_DIR=$LAKE_DIR"

SRC="jobs/abc-explorer2-diophantine/ABCExplorer2Diophantine.lean"
cp "$SRC" "$LAKE_DIR/ABCExplorer2Diophantine.lean"

pushd "$LAKE_DIR" > /dev/null
git rev-parse HEAD > "$GITHUB_WORKSPACE/out/mathlib-commit.txt" || true
echo "=== Compiling ABCExplorer2Diophantine.lean ==="
lake env lean -DwarningAsError=true -o "$GITHUB_WORKSPACE/out/ABCExplorer2Diophantine.olean" ABCExplorer2Diophantine.lean 2>&1 | tee "$GITHUB_WORKSPACE/out/kernel.log"
popd > /dev/null

echo "=== Running exact Python verification ==="
python3 jobs/abc-explorer2-diophantine/verify_explorer2.py | tee out/python_verification.json

echo "=== Auditing Lean axioms and zero-sorry ==="
python3 - << 'PY'
import hashlib, json, re
from pathlib import Path

src = Path("jobs/abc-explorer2-diophantine/ABCExplorer2Diophantine.lean")
text = src.read_text()
log = Path("out/kernel.log").read_text()

assert not re.search(r"\b(sorry|admit|native_decide)\b", text), "Forbidden tactic/sorry in source"
assert not re.search(r"^\s*(axiom|unsafe)\b", text, re.M), "Forbidden axiom/unsafe in source"
assert "sorryAx" not in log, "sorryAx found in kernel log"
assert "error:" not in log, "Compiler error in kernel log"

expected = re.findall(r"^#print axioms (ABCExplorer2\.\w+)", text, re.M)
assert len(expected) == 16 and len(set(expected)) == 16, f"Expected 16 unique axioms checks, got {len(expected)}"

allowed = {"propext", "Classical.choice", "Quot.sound"}
found = {}
for name, body in re.findall(r"'?(ABCExplorer2\.\w+)'? depends on axioms:\s*\[([^\]]*)\]", log, re.S):
    axioms = [s.strip() for s in body.split(",") if s.strip()]
    assert set(axioms) <= allowed, f"Forbidden axiom in {name}: {axioms}"
    found[name] = sorted(axioms)
for name in re.findall(r"'?(ABCExplorer2\.\w+)'? does not depend on any axioms", log):
    found[name] = []

assert set(found) == set(expected), {
    "missing": sorted(set(expected) - set(found)),
    "extra": sorted(set(found) - set(expected)),
}
assert Path("out/ABCExplorer2Diophantine.olean").is_file(), "Missing compiled .olean"

summary = {
    "status": "LEAN_VERIFIED",
    "theorem_count": len(found),
    "axioms": found,
    "lean_version": Path("out/lean-version.txt").read_text().strip(),
    "mathlib_commit": Path("out/mathlib-commit.txt").read_text().strip() if Path("out/mathlib-commit.txt").is_file() else "",
    "source_sha256": hashlib.sha256(src.read_bytes()).hexdigest(),
    "original_abc_closed": False,
}
Path("out/summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary, indent=2))
PY
