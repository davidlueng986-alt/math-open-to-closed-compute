#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/../.." && pwd)"
LEAN_FILE="${SCRIPT_DIR}/Erdos64Wave10Agent7.lean"
OUT_DIR="${ROOT_DIR}/out"
mkdir -p "${OUT_DIR}"

lean --version
LAKE_DIR="/opt/mathlib4"
echo "Detected LAKE_DIR=${LAKE_DIR}"

# 1. Static check for forbidden tokens (sorry, axiom, native_decide, admit)
if grep -En '\b(sorry|admit|native_decide|axiom)\b' "${LEAN_FILE}" | grep -v '^\s*--' ; then
  echo "ERROR: Forbidden token detected in ${LEAN_FILE}"
  exit 1
fi

# 2. Copy into Mathlib workspace and compile with -DwarningAsError=true
cp "${LEAN_FILE}" "${LAKE_DIR}/Erdos64Wave10Agent7.lean"
pushd "${LAKE_DIR}" > /dev/null
lake env lean -DwarningAsError=true -o "${OUT_DIR}/Erdos64Wave10Agent7.olean" Erdos64Wave10Agent7.lean
echo "CLEAN COMPILE PASS: Erdos64Wave10Agent7.lean (-DwarningAsError=true)"

# 3. Axiom audit across all 24 theorems (using compiled .olean in OUT_DIR via LEAN_PATH)
THEOREMS=(
  "E64Wave10Agent7.hasPow2_swap_xy"
  "E64Wave10Agent7.hasPow2_swap_yz"
  "E64Wave10Agent7.hasPow2_swap_xz"
  "E64Wave10Agent7.simpleCycle_of_word"
  "E64Wave10Agent7.hasPow2_of_word_len8"
  "E64Wave10Agent7.hasPow2_of_word_len16"
  "E64Wave10Agent7.hasPow2_of_sq_eq_one"
  "E64Wave10Agent7.hasPow2_of_pow4_eq_one"
  "E64Wave10Agent7.hasPow2_of_pow8_eq_one"
  "E64Wave10Agent7.hasPow2_of_xyz_eq_one"
  "E64Wave10Agent7.hasPow2_of_xyxz_eq_one"
  "E64Wave10Agent7.hasPow2_of_xyxyz_eq_one"
  "E64Wave10Agent7.hasPow2_of_xyxyxyz_eq_one"
  "E64Wave10Agent7.hasPow2_of_xyxzxyz_eq_one"
  "E64Wave10Agent7.hasPow2_of_xyxyzxz_eq_one"
  "E64Wave10Agent7.hasPow2_of_xyxyxz_eq_one"
  "E64Wave10Agent7.hasPow2_of_xyz_sq_and_xy_cube"
  "E64Wave10Agent7.hasPow2_of_xyz_sq_eq_one"
  "E64Wave10Agent7.hasPow2_of_comm_xy_yz"
  "E64Wave10Agent7.hasPow2_of_evalA_eq_one"
  "E64Wave10Agent7.hasPow2_of_xyxzyz_eq_one"
  "E64Wave10Agent7.hasPow2_of_comm_y_xz"
  "E64Wave10Agent7.metabelian_W16_prod_eq_one"
  "E64Wave10Agent7.metabelian_cay3Inv_has_pow2_cycle"
)

cat > AuditWave10Agent7.lean << 'EOF'
import Erdos64Wave10Agent7
EOF
for thm in "${THEOREMS[@]}"; do
  echo "#print axioms ${thm}" >> AuditWave10Agent7.lean
done

BASE_LEAN_PATH="$(lake env printenv LEAN_PATH)"
if ! LEAN_PATH="${BASE_LEAN_PATH}:${OUT_DIR}" lean AuditWave10Agent7.lean > "${OUT_DIR}/axioms_raw.txt" 2>&1 ; then
  echo "ERROR: Axiom audit failed:"
  cat "${OUT_DIR}/axioms_raw.txt"
  exit 1
fi
cat "${OUT_DIR}/axioms_raw.txt"
popd > /dev/null

python3 - "${OUT_DIR}/axioms_raw.txt" "${LEAN_FILE}" "${OUT_DIR}/lean_verification.json" << 'PYEOF'
import json, hashlib, re, sys

raw_path, lean_path, out_path = sys.argv[1], sys.argv[2], sys.argv[3]
text = open(raw_path).read()

allowed = {"propext", "Classical.choice", "Quot.sound"}
axioms = {}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
    name = m.group(1)
    ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
    axioms[name] = sorted(ax_list)
for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
    axioms[m.group(1)] = []

assert len(axioms) == 24, f"Expected 24 theorems, got {len(axioms)}"
for name, axs in axioms.items():
    bad = [a for a in axs if a not in allowed]
    assert not bad, f"Disallowed axioms in {name}: {bad}"

sha = hashlib.sha256(open(lean_path, "rb").read()).hexdigest()
res = {
    "status": "PASS",
    "module": "Erdos64Wave10Agent7",
    "theorem_count": len(axioms),
    "axioms": axioms,
    "source_sha256": {"Erdos64Wave10Agent7.lean": sha},
}
open(out_path, "w").write(json.dumps(res, indent=2) + "\n")
print(json.dumps(res, indent=2))
PYEOF
