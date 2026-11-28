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

SRC="jobs/erdos64-wave9-agent10-lean/Erdos64Wave9Agent10.lean"
cp "$SRC" "$LAKE_DIR/Erdos64Wave9Agent10.lean"

cat > "$LAKE_DIR/AuditWave9Agent10.lean" << 'EOF'
import Erdos64Wave9Agent10

#print axioms E64Wave9Agent10.hasPowerCycle_of_hasC4OrC8
#print axioms E64Wave9Agent10.SimpleCycle.ofList
#print axioms E64Wave9Agent10.SimpleCycle.ofTwoArcs
#print axioms E64Wave9Agent10.SimpleCycle.ofFn
#print axioms E64Wave9Agent10.cayley_order_pow2_cycle
#print axioms E64Wave9Agent10.cayley_two_involutions_pow2_cycle
#print axioms E64Wave9Agent10.cayley_commuting_pair_c4
#print axioms E64Wave9Agent10.cayley_commutator_pow2_cycle
#print axioms E64Wave9Agent10.cayley_normal_2subgroup_involution_closure
#print axioms E64Wave9Agent10.cayley_normal_sylow2_closure
#print axioms E64Wave9Agent10.cayley_nilpotent_class2_c4_or_c8
#print axioms E64Wave9Agent10.abelian_igraph_c4_or_c8
#print axioms E64Wave9Agent10.generalized_petersen_c4_or_c8
#print axioms E64Wave9Agent10.truncation_interval_hits_pow2
#print axioms E64Wave9Agent10.truncation_dyadic_gap_obstruction
#print axioms E64Wave9Agent10.truncation_realizes_exact_length
#print axioms E64Wave9Agent10.truncation_unconditional_closure
#print axioms E64Wave9Agent10.ThreeBridgedCycles.exists_cycle_11
#print axioms E64Wave9Agent10.ThreeBridgedCycles.exists_cycle_22
#print axioms E64Wave9Agent10.ThreeBridgedCycles.exists_cycle_33
#print axioms E64Wave9Agent10.ThreeBridgedCycles.exists_cycle_longA1_shortB1
#print axioms E64Wave9Agent10.ThreeBridgedCycles.exists_cycle_longA2_shortB2
#print axioms E64Wave9Agent10.ThreeBridgedCycles.exists_cycle_longA3_shortB3
#print axioms E64Wave9Agent10.ThreeBridgedCycles.exists_cycle_shortA1_longB1
#print axioms E64Wave9Agent10.ThreeBridgedCycles.exists_cycle_shortA2_longB2
#print axioms E64Wave9Agent10.ThreeBridgedCycles.exists_cycle_shortA3_longB3
#print axioms E64Wave9Agent10.ThreeBridgedCycles.exists_cycle_longA1_longB1
#print axioms E64Wave9Agent10.ThreeBridgedCycles.exists_cycle_longA2_longB2
#print axioms E64Wave9Agent10.ThreeBridgedCycles.exists_cycle_longA3_longB3
#print axioms E64Wave9Agent10.three_bridge_c5_c5_c4_or_c8
#print axioms E64Wave9Agent10.three_bridge_c5_c6_c4_or_c8
#print axioms E64Wave9Agent10.metabelian_three_involution_word16
#print axioms E64Wave9Agent10.metabelian_ab_word14
EOF

pushd "$LAKE_DIR" > /dev/null
lake env lean -DwarningAsError=true -o Erdos64Wave9Agent10.olean Erdos64Wave9Agent10.lean
LEAN_PATH=".:$(lake env printenv LEAN_PATH)" lake env lean -DwarningAsError=true AuditWave9Agent10.lean > /tmp/axioms.txt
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

if len(axioms) != 33:
    raise SystemExit(f"Expected 33 audited declarations, got {len(axioms)}")

sha = hashlib.sha256(open("jobs/erdos64-wave9-agent10-lean/Erdos64Wave9Agent10.lean", "rb").read()).hexdigest()
summary = {
    "status": "PASS",
    "module": "Erdos64Wave9Agent10",
    "theorem_count": len(axioms),
    "axioms": axioms,
    "source_sha256": {"Erdos64Wave9Agent10.lean": sha}
}
with open("out/summary.json", "w") as f:
    json.dump(summary, f, indent=2)
print(json.dumps(summary, indent=2))
PY
