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

cp jobs/erdos64-wave10-agent1-lean/Erdos64Wave10Agent1Core.lean "$LAKE_DIR/Erdos64Wave10Agent1Core.lean"
cp jobs/erdos64-wave10-agent1-lean/Erdos64Wave10Agent1Metabelian3.lean "$LAKE_DIR/Erdos64Wave10Agent1Metabelian3.lean"
cp jobs/erdos64-wave10-agent1-lean/Erdos64Wave10Agent1Master.lean "$LAKE_DIR/Erdos64Wave10Agent1Master.lean"

cat > "$LAKE_DIR/AuditWave10Agent1.lean" << 'EOF'
import Erdos64Wave10Agent1Core
import Erdos64Wave10Agent1Metabelian3
import Erdos64Wave10Agent1Master

#print axioms E64Wave10Agent1.SimpleCycle.ofList
#print axioms E64Wave10Agent1.derivedSubgroup_normal
#print axioms E64Wave10Agent1.cayley_cycle_of_word
#print axioms E64Wave10Agent1.involution_comm_c4
#print axioms E64Wave10Agent1.involution_order4_c4_or_c8
#print axioms E64Wave10Agent1.involution_in_abelian_normal_3inv
#print axioms E64Wave10Agent1.comm_ts_c4
#print axioms E64Wave10Agent1.ts_inv_c4
#print axioms E64Wave10Agent1.gen_order4_or_8_cycle
#print axioms E64Wave10Agent1.involution_in_abelian_normal_1inv
#print axioms E64Wave10Agent1.element_in_abelian_normal_1inv
#print axioms E64Wave10Agent1.bipartite_abelian_three_step_all_girths
#print axioms E64Wave10Agent1.generalized_dihedral_3inv_all_girths
#print axioms E64Wave10Agent1.case2_inverted_dihedral_3inv_all_girths
#print axioms E64Wave10Agent1.metabelian_3inv_all_girths_unconditional
#print axioms E64Wave10Agent1.ts2_inv_1inv_all_girths
#print axioms E64Wave10Agent1.metabelian_1inv_s2_in_abelian_normal_all_girths
#print axioms E64Wave10Agent1.metabelian_exp2_abelianization_master_closure
#print axioms E64Wave10Agent1.interval_contains_pow2
#print axioms E64Wave10Agent1.interval_expansion_has_pow2
#print axioms E64Wave10Agent1.clawfree_c3_factor_band_has_pow2
EOF

pushd "$LAKE_DIR" > /dev/null
BASE_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH=".:$BASE_PATH"
echo "=== Compiling Erdos64Wave10Agent1Core.lean ==="
lake env lean -DwarningAsError=true -o Erdos64Wave10Agent1Core.olean Erdos64Wave10Agent1Core.lean
echo "=== Compiling Erdos64Wave10Agent1Metabelian3.lean ==="
lake env lean -DwarningAsError=true -o Erdos64Wave10Agent1Metabelian3.olean Erdos64Wave10Agent1Metabelian3.lean
echo "=== Compiling Erdos64Wave10Agent1Master.lean ==="
lake env lean -DwarningAsError=true -o Erdos64Wave10Agent1Master.olean Erdos64Wave10Agent1Master.lean
echo "=== Auditing axioms ==="
lake env lean -DwarningAsError=true AuditWave10Agent1.lean > /tmp/axioms.txt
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

if len(axioms) != 21:
    raise SystemExit(f"Expected 21 audited declarations, got {len(axioms)}")

files = [
    "Erdos64Wave10Agent1Core.lean",
    "Erdos64Wave10Agent1Metabelian3.lean",
    "Erdos64Wave10Agent1Master.lean",
]
shas = {}
for fn in files:
    shas[fn] = hashlib.sha256(open(f"jobs/erdos64-wave10-agent1-lean/{fn}", "rb").read()).hexdigest()

summary = {
    "status": "PASS",
    "module": "E64Wave10Agent1",
    "theorem_count": len(axioms),
    "axioms": axioms,
    "source_sha256": shas
}
with open("out/summary.json", "w") as f:
    json.dump(summary, f, indent=2)
print(json.dumps(summary, indent=2))
PY
