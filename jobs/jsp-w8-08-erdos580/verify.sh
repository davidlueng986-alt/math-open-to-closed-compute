#!/usr/bin/env bash
set -euo pipefail

JOB_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_FILE="$JOB_DIR/Erdos580Structural.lean"

echo "=== Step 1: Python tree-core census & adversarial verification ==="
python3 "$JOB_DIR/erdos580_verify.py"

echo "=== Step 2: Locate prebuilt Lean 4 + Mathlib workspace ==="
MATHLIB_DIR=""
for cand in /opt/mathlib /opt/lean /opt/lean-workspace /workspace /root/mathlib /lean; do
  if [ -f "$cand/lakefile.toml" ] || [ -f "$cand/lakefile.lean" ]; then
    MATHLIB_DIR="$cand"
    break
  fi
done
if [ -z "$MATHLIB_DIR" ]; then
  FOUND="$(find / -maxdepth 3 \( -name lakefile.toml -o -name lakefile.lean \) 2>/dev/null | head -n 1 || true)"
  if [ -n "$FOUND" ]; then
    MATHLIB_DIR="$(dirname "$FOUND")"
  fi
fi
echo "Using MATHLIB_DIR=$MATHLIB_DIR"
lean --version

echo "=== Step 3: Compile Erdos580Structural.lean and audit axioms ==="
OUT_LOG="$(mktemp)"
(cd "$MATHLIB_DIR" && lake env lean "$LEAN_FILE") 2>&1 | tee "$OUT_LOG"

echo "=== Step 4: Adversarial axiom & sorry audit ==="
python3 - "$LEAN_FILE" "$OUT_LOG" << 'PYEOF'
import re, sys

lean_path, log_path = sys.argv[1], sys.argv[2]
src = open(lean_path).read()
log = open(log_path).read()

# Check no sorryAx or custom axioms in #print axioms output
allowed = {"propext", "Classical.choice", "Quot.sound"}
printed = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
expected_theorems = {
    "Erdos580.edge_minimal_host_reduction",
    "Erdos580.bipartite_embeds_in_complete_biclique",
    "Erdos580.independent_L_embeds_all_bipartite",
    "Erdos580.delta_le_one_bipartite_averaging",
    "Erdos580.core_in_L_leaf_completion",
    "Erdos580.loebl_high_delta_star_core",
    "Erdos580.loebl_core_le_three_closure",
}
found = {}
for name, ax_str in printed:
    axs = {a.strip() for a in ax_str.split(",") if a.strip()}
    bad = axs - allowed
    assert not bad, f"Disallowed axioms on {name}: {bad}"
    found[name] = axs

missing = expected_theorems - set(found.keys())
assert not missing, f"Missing #print axioms output for: {missing}"
assert "sorryAx" not in log, "sorryAx appeared in log!"
print(f"AXIOM AUDIT PASSED: {len(found)}/{len(expected_theorems)} theorems verified on standard axioms only.")
PYEOF
