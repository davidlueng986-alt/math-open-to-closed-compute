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

cp jobs/wave10_agent10/Wave10Agent10Metabelian.lean "$LAKE_DIR/Wave10Agent10Metabelian.lean"
cp jobs/wave10_agent10/Wave10Agent10ClawFree.lean "$LAKE_DIR/Wave10Agent10ClawFree.lean"

cat > "$LAKE_DIR/AuditWave10Agent10.lean" << 'EOF'
import Wave10Agent10Metabelian
import Wave10Agent10ClawFree

#print axioms E64Wave10Agent10.hasCycleLen_of_fin
#print axioms E64Wave10Agent10.cayley3Inv_cycle_of_word
#print axioms E64Wave10Agent10.inv3_c4_of_comm
#print axioms E64Wave10Agent10.inv3_no_c3_of_no_c4
#print axioms E64Wave10Agent10.inv3_c4_or_c8_of_ord4
#print axioms E64Wave10Agent10.inv3_no_c5_of_no_c4_c8
#print axioms E64Wave10Agent10.inv3_no_c7_331_of_no_c4
#print axioms E64Wave10Agent10.inv3_girthGe6_of_no_c4_c8
#print axioms E64Wave10Agent10.inv3_c8_of_cycReduced_len8
#print axioms E64Wave10Agent10.inv3_dihedral_len6_c8
#print axioms E64Wave10Agent10.inv3_central_product_c8
#print axioms E64Wave10Agent10.inv3_len16_collision_reduces_to_len6
#print axioms E64Wave10Agent10.inv3_genDih_unconditional_hasPower
#print axioms E64Wave10Agent10.metabelian_gen_not_in_commutator
#print axioms E64Wave10Agent10.metabelian_w16_eq_one
#print axioms E64Wave10Agent10.metabelian_inv3_no_len7
#print axioms E64Wave10Agent10.metabelian_w16_collision_dichotomy
#print axioms E64Wave10Agent10.metabelian_three_involution_unconditional_hasPower
#print axioms E64Wave10Agent10.nilpotent_class3_three_involution_hasPower
#print axioms E64Wave10Agent10.pow2_in_double_interval
#print axioms E64Wave10Agent10.c4Free_of_not_hasPow2Cycle
#print axioms E64Wave10Agent10.clawFree_c4Free_minDeg4_unique_partner
#print axioms E64Wave10Agent10.no_three_triangles_share_vertex
#print axioms E64Wave10Agent10.triangleGraph_minDeg_ge_three
#print axioms E64Wave10Agent10.exists_fin_cycle_of_minDeg2
#print axioms E64Wave10Agent10.exists_chordless_cycle_of_minDeg2
#print axioms E64Wave10Agent10.chordless_triangle_cycle_lifts_interval
#print axioms E64Wave10Agent10.clawFree_minDeg4_unconditional_hasPower
#print axioms E64Wave10Agent10.lineGraph_clawFree
#print axioms E64Wave10Agent10.lineGraph_minDeg3_unconditional_hasPower
EOF

pushd "$LAKE_DIR" > /dev/null
echo "Compiling Wave10Agent10Metabelian.lean..."
lake env lean -DwarningAsError=true -o Wave10Agent10Metabelian.olean Wave10Agent10Metabelian.lean
echo "Compiling Wave10Agent10ClawFree.lean..."
lake env lean -DwarningAsError=true -o Wave10Agent10ClawFree.olean Wave10Agent10ClawFree.lean
echo "Auditing axioms..."
lake env lean -DwarningAsError=true AuditWave10Agent10.lean > /tmp/axioms.txt
popd > /dev/null

cat /tmp/axioms.txt
cp /tmp/axioms.txt out/axioms.txt

python3 - << 'PY'
import json, hashlib, re

with open("out/axioms.txt") as f:
    text = f.read()

axioms = {}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
    name = m.group(1)
    ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for a in ax_list:
        if a not in allowed:
            raise SystemExit(f"FORBIDDEN AXIOM {a} in {name}")
    axioms[name] = sorted(ax_list)

for m0 in re.finditer(r"'([^']+)' does not depend on any axioms", text):
    axioms[m0.group(1)] = []

if len(axioms) != 30:
    raise SystemExit(f"Expected 30 audited declarations, got {len(axioms)}")

sha_m = hashlib.sha256(open("jobs/wave10_agent10/Wave10Agent10Metabelian.lean", "rb").read()).hexdigest()
sha_c = hashlib.sha256(open("jobs/wave10_agent10/Wave10Agent10ClawFree.lean", "rb").read()).hexdigest()
summary = {
    "status": "PASS",
    "modules": ["Wave10Agent10Metabelian", "Wave10Agent10ClawFree"],
    "theorem_count": len(axioms),
    "axioms": axioms,
    "source_sha256": {
        "Wave10Agent10Metabelian.lean": sha_m,
        "Wave10Agent10ClawFree.lean": sha_c
    }
}
with open("out/summary.json", "w") as f:
    json.dump(summary, f, indent=2)
print(json.dumps(summary, indent=2))
PY
