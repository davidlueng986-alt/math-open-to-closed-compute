#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(pwd)"
SRC="$REPO_ROOT/jobs/wave9_agent2/Erdos64Wave9Agent2.lean"
OUT_DIR="$REPO_ROOT/out"
mkdir -p "$OUT_DIR"

lean --version

if [ -d "/opt/mathlib4" ]; then
  LAKE_DIR="/opt/mathlib4"
elif [ -d "/root/mathlib4" ]; then
  LAKE_DIR="/root/mathlib4"
else
  echo "ERROR: Cannot find Mathlib4 Lake directory" >&2
  exit 1
fi
echo "Detected LAKE_DIR=$LAKE_DIR"

# Static hygiene check (stripping Lean comments first): forbid sorry, admit, native_decide
python3 - "$SRC" << 'PYCHK'
import re, sys
s = open(sys.argv[1], "r", encoding="utf-8").read()
s = re.sub(r'/-.*?-/', '', s, flags=re.S)
s = re.sub(r'--[^\n]*', '', s)
bad = re.findall(r'\b(sorry|admit|native_decide)\b', s)
if bad:
    raise SystemExit(f"ERROR: Forbidden tokens found in code: {bad}")
print("Static hygiene check: PASS (zero sorry/admit/native_decide in code)")
PYCHK

cp "$SRC" "$LAKE_DIR/Erdos64Wave9Agent2.lean"

cat > "$LAKE_DIR/AuditWave9Agent2.lean" << 'EOF'
import Erdos64Wave9Agent2

#print axioms E64Wave9Agent2.abelian_normal_intersection_external_c4_or_c8
#print axioms E64Wave9Agent2.abelian_normal_intersection_c4_or_c8
#print axioms E64Wave9Agent2.normal_elem2_same_coset_c4
#print axioms E64Wave9Agent2.normal_elem2_lift_cycle
#print axioms E64Wave9Agent2.normal_elem2_eg_lift
#print axioms E64Wave9Agent2.abelian_bicayley_zero_c4_c8_c16
#print axioms E64Wave9Agent2.abelian_bicayley_c4_c8_c16
#print axioms E64Wave9Agent2.index2_abelian_cayley_c4_c8_c16
#print axioms E64Wave9Agent2.klein_by_z2_bipartite_c4_c8_c16
#print axioms E64Wave9Agent2.three_involutions_prod_sq_one_c4_c8_c16
#print axioms E64Wave9Agent2.metabelian_subcase4b_c4_c8_c16
#print axioms E64Wave9Agent2.metabelian_bipartite_main_c4_c8_c16
#print axioms E64Wave9Agent2.metabelian_three_involutions_c4_c8_c16
#print axioms E64Wave9Agent2.metabelian_three_involutions_eg
#print axioms E64Wave9Agent2.elem2_by_metabelian_three_involutions_eg
EOF

(
  cd "$LAKE_DIR"
  lake env lean -DwarningAsError=true -o "$LAKE_DIR/Erdos64Wave9Agent2.olean" "$LAKE_DIR/Erdos64Wave9Agent2.lean"
  LEAN_PATH="$LAKE_DIR:$(lake env printenv LEAN_PATH)" lake env lean "$LAKE_DIR/AuditWave9Agent2.lean" | tee "$OUT_DIR/axioms.txt"
)

python3 - "$SRC" "$OUT_DIR/axioms.txt" "$OUT_DIR/verification.json" << 'PYEOF'
import hashlib, json, re, sys

src_path, ax_path, out_path = sys.argv[1], sys.argv[2], sys.argv[3]
sha256 = hashlib.sha256(open(src_path, "rb").read()).hexdigest()
text = open(ax_path, "r", encoding="utf-8").read()

allowed = {"propext", "Classical.choice", "Quot.sound"}
axioms = {}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
    thm = m.group(1)
    ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
    bad = [a for a in ax_list if a not in allowed]
    if bad:
        raise SystemExit(f"ERROR: Disallowed axioms for {thm}: {bad}")
    axioms[thm] = sorted(ax_list)

if len(axioms) != 15:
    raise SystemExit(f"ERROR: Expected 15 audited theorems, got {len(axioms)}")

report = {
    "status": "PASS",
    "module": "Erdos64Wave9Agent2",
    "theorem_count": len(axioms),
    "axioms": axioms,
    "source_sha256": {"Erdos64Wave9Agent2.lean": sha256},
}
with open(out_path, "w", encoding="utf-8") as f:
    json.dump(report, f, indent=2)
print(json.dumps(report, indent=2))
PYEOF
