#!/usr/bin/env bash
set -euo pipefail

lean --version
LAKE_DIR="/opt/mathlib4"
echo "Using LAKE_DIR=${LAKE_DIR}"

JOB_DIR="$(pwd)/jobs/erdos64-wave10-agent9"
OUT_DIR="$(pwd)/out"
mkdir -p "${OUT_DIR}"

# 1. Strict compilation with -DwarningAsError=true and .olean output
lake --dir "${LAKE_DIR}" env lean -DwarningAsError=true \
  -o "${OUT_DIR}/Erdos64Wave10Agent9.olean" \
  "${JOB_DIR}/Erdos64Wave10Agent9.lean"

# 2. Axiom audit on all 20 exported theorems
cat > "${OUT_DIR}/Audit.lean" << 'EOF'
import Erdos64Wave10Agent9

#print axioms E64Wave10Agent9.HasPow2CycleLe16.toHasPow2Cycle
#print axioms E64Wave10Agent9.quotDerived_mul_comm
#print axioms E64Wave10Agent9.simpleCycle_of_word
#print axioms E64Wave10Agent9.word_len8_has_c4_or_c8
#print axioms E64Wave10Agent9.word_len16_has_c4_or_c8_or_c16
#print axioms E64Wave10Agent9.cayley_c4_of_commuting
#print axioms E64Wave10Agent9.metabelian_type0_of_mem_derived
#print axioms E64Wave10Agent9.metabelian_type0_of_mul_mem_derived
#print axioms E64Wave10Agent9.cayley_type0_of_klein_rel
#print axioms E64Wave10Agent9.metabelian_type0_of_cyclo6_rel
#print axioms E64Wave10Agent9.metabelian_type0_erdos_gyarfas
#print axioms E64Wave10Agent9.odd_order_metabelian_erdos_gyarfas
#print axioms E64Wave10Agent9.cayley_inv_c4_or_c8_of_pow4
#print axioms E64Wave10Agent9.metabelian_inv_of_mem_derived
#print axioms E64Wave10Agent9.cayley_inv_c4_or_c8_of_double_comm
#print axioms E64Wave10Agent9.cayley_inv_c4_or_c8_of_dihedral_rel
#print axioms E64Wave10Agent9.cayley_inv_c4_or_c8_of_cube_rel
#print axioms E64Wave10Agent9.gendih_three_involution_erdos_gyarfas
#print axioms E64Wave10Agent9.metabelian_three_involution_erdos_gyarfas
#print axioms E64Wave10Agent9.metabelian_deg_ge_5_erdos_gyarfas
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
if len(axioms_map) != 20:
    print(f"FAIL: expected 20 audited theorems, got {len(axioms_map)}")
    sys.exit(1)
sha = hashlib.sha256(open("jobs/erdos64-wave10-agent9/Erdos64Wave10Agent9.lean", "rb").read()).hexdigest()
res = {
    "status": "PASS",
    "module": "Erdos64Wave10Agent9",
    "theorem_count": len(axioms_map),
    "axioms": axioms_map,
    "source_sha256": {"Erdos64Wave10Agent9.lean": sha},
}
open("out/lean_audit.json", "w").write(json.dumps(res, indent=2))
print(json.dumps(res, indent=2))
PY
