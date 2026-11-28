#!/usr/bin/env bash
set -euo pipefail

mkdir -p out
lean --version

LAKE_DIR=""
for cand in /opt/mathlib4 /opt/lean-project /workspace/mathlib4; do
  if [ -d "$cand" ]; then
    LAKE_DIR="$cand"
    break
  fi
done
echo "Detected LAKE_DIR=$LAKE_DIR"

SRC="jobs/erdos64-wave9-agent1-lean/Erdos64Wave9Agent1.lean"
cp "$SRC" "$LAKE_DIR/Erdos64Wave9Agent1.lean"

cat > "$LAKE_DIR/AuditWave9Agent1.lean" << 'EOF'
import Erdos64Wave9Agent1

#print axioms E64Wave9Agent1.SimpleCycle.ofList
#print axioms E64Wave9Agent1.two_group_voltage_lift_pow2_cycle
#print axioms E64Wave9Agent1.abelian_voltage_lift_figure_eight
#print axioms E64Wave9Agent1.generalized_petersen_has_c4_or_c8
#print axioms E64Wave9Agent1.generalized_petersen_two_group_cover_closed
#print axioms E64Wave9Agent1.abelian_cayley_has_c4
#print axioms E64Wave9Agent1.cayley_nonbacktracking_closed_walk_simple_of_girth
#print axioms E64Wave9Agent1.metabelian_three_involution_W16_prod_eq_one
#print axioms E64Wave9Agent1.metabelian_three_involution_girth9_has_c16
#print axioms E64Wave9Agent1.three_involution_W16_c2cubed_collision_collapse
#print axioms E64Wave9Agent1.metabelian_one_involution_W32_prod_eq_one
#print axioms E64Wave9Agent1.metabelian_one_involution_girth17_has_c32
#print axioms E64Wave9Agent1.generalized_dihedral_W16_prod_eq_one
#print axioms E64Wave9Agent1.generalized_dihedral_girth9_has_c16
#print axioms E64Wave9Agent1.element_pow2_order_cycle
#print axioms E64Wave9Agent1.two_involution_pow2_order_cycle
EOF

pushd "$LAKE_DIR" > /dev/null
lake env lean -DwarningAsError=true Erdos64Wave9Agent1.lean
lake env lean -DwarningAsError=true AuditWave9Agent1.lean > /tmp/axioms.txt
popd > /dev/null

cat /tmp/axioms.txt
cp /tmp/axioms.txt out/axioms.txt

python3 - << 'PY'
import json, hashlib, re

with open("out/axioms.txt") as f:
    text = f.read()

axioms = {}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for line in text.splitlines():
    m = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line.strip())
    if m:
        name = m.group(1)
        ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
        for a in ax_list:
            if a not in allowed:
                raise SystemExit(f"FORBIDDEN AXIOM {a} in {name}")
        axioms[name] = sorted(ax_list)

if len(axioms) != 16:
    raise SystemExit(f"Expected 16 audited declarations, got {len(axioms)}")

sha = hashlib.sha256(open("jobs/erdos64-wave9-agent1-lean/Erdos64Wave9Agent1.lean", "rb").read()).hexdigest()
summary = {
    "status": "PASS",
    "module": "Erdos64Wave9Agent1",
    "theorem_count": len(axioms),
    "axioms": axioms,
    "source_sha256": {"Erdos64Wave9Agent1.lean": sha}
}
with open("out/summary.json", "w") as f:
    json.dump(summary, f, indent=2)
print(json.dumps(summary, indent=2))
PY
