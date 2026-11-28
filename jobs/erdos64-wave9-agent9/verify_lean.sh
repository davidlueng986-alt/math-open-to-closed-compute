#!/usr/bin/env bash
set -euo pipefail

lean --version
LAKE_DIR="/opt/mathlib4"
echo "Using LAKE_DIR=${LAKE_DIR}"

JOB_DIR="$(pwd)/jobs/erdos64-wave9-agent9"
OUT_DIR="$(pwd)/out"
mkdir -p "${OUT_DIR}"

# 1. Strict compilation with -DwarningAsError=true and .olean output
lake --dir "${LAKE_DIR}" env lean -DwarningAsError=true \
  -o "${OUT_DIR}/Erdos64Wave9Agent9.olean" \
  "${JOB_DIR}/Erdos64Wave9Agent9.lean"

# 2. Axiom audit on all 14 exported theorems
cat > "${OUT_DIR}/Audit.lean" << 'EOF'
import Erdos64Wave9Agent9

#print axioms E64Wave9Agent9.cayley_pow2_cycle_of_orderOf_pow2
#print axioms E64Wave9Agent9.cayley_c4_of_commuting
#print axioms E64Wave9Agent9.abelian_cayley_erdos_gyarfas
#print axioms E64Wave9Agent9.cayley_pow2_cycle_of_two_involutions_pow2
#print axioms E64Wave9Agent9.two_group_cayley_erdos_gyarfas
#print axioms E64Wave9Agent9.normal_two_subgroup_lift
#print axioms E64Wave9Agent9.normal_two_subgroup_collision
#print axioms E64Wave9Agent9.normal_two_subgroup_intersection
#print axioms E64Wave9Agent9.normal_two_subgroup_master_reduction
#print axioms E64Wave9Agent9.has_c3_of_triangle
#print axioms E64Wave9Agent9.has_c4_of_two_common_neighbors
#print axioms E64Wave9Agent9.k4_has_c4
#print axioms E64Wave9Agent9.c4_of_two_private_deg3_in_bag4
#print axioms E64Wave9Agent9.c3_of_forgotten_neighbor_in_bag4
#print axioms E64Wave9Agent9.treewidth3_penultimate_dichotomy
#print axioms E64Wave9Agent9.treewidth3_triangle_free_erdos_gyarfas
EOF

LEAN_PATH="${OUT_DIR}:$(lake --dir "${LAKE_DIR}" env printenv LEAN_PATH)" \
  lean "${OUT_DIR}/Audit.lean" | tee "${OUT_DIR}/axioms.log"

# 3. Verify zero forbidden axioms (sorryAx, Lean.ofReduceBool, Lean.trustCompiler)
python3 - << 'PY'
import re, json, hashlib, sys
log = open("out/axioms.log").read()
forbidden = ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"]
for bad in forbidden:
    if bad in log:
        print(f"FAIL: forbidden axiom {bad} found!")
        sys.exit(1)
entries = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.S)
allowed = {"propext", "Classical.choice", "Quot.sound"}
axioms_map = {}
for name, ax_str in entries:
    axs = [a.strip() for a in ax_str.replace("\n", " ").split(",") if a.strip()]
    for a in axs:
        if a not in allowed:
            print(f"FAIL: non-standard axiom {a} in {name}")
            sys.exit(1)
    axioms_map[name] = axs
if len(axioms_map) != 16:
    print(f"FAIL: expected 16 audited theorems, got {len(axioms_map)}")
    sys.exit(1)
sha = hashlib.sha256(open("jobs/erdos64-wave9-agent9/Erdos64Wave9Agent9.lean", "rb").read()).hexdigest()
res = {
    "status": "PASS",
    "module": "Erdos64Wave9Agent9",
    "theorem_count": len(axioms_map),
    "axioms": axioms_map,
    "source_sha256": {"Erdos64Wave9Agent9.lean": sha},
}
open("out/lean_audit.json", "w").write(json.dumps(res, indent=2))
print(json.dumps(res, indent=2))
PY
