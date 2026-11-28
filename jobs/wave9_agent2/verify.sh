#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(pwd)"
SRC_FILE="${ROOT_DIR}/jobs/wave9_agent2/Erdos64Wave9Agent2.lean"
OUT_DIR="${ROOT_DIR}/out"
mkdir -p "${OUT_DIR}"

lean --version
LAKE_DIR="/opt/mathlib4"
echo "Detected LAKE_DIR=${LAKE_DIR}"

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "${TMP_DIR}"' EXIT

cp "${SRC_FILE}" "${TMP_DIR}/Erdos64Wave9Agent2.lean"

# Build .olean with -DwarningAsError=true
(
  cd "${LAKE_DIR}"
  LEAN_PATH="${TMP_DIR}:$(lake env printenv LEAN_PATH)" \
    lake env lean -DwarningAsError=true -o "${TMP_DIR}/Erdos64Wave9Agent2.olean" \
    "${TMP_DIR}/Erdos64Wave9Agent2.lean"
)

# Audit axioms on all 15 main theorems
THEOREMS=(
  "E64Wave9Agent2.abelian_normal_intersection_external_c4_or_c8"
  "E64Wave9Agent2.abelian_normal_intersection_c4_or_c8"
  "E64Wave9Agent2.normal_elem2_same_coset_c4"
  "E64Wave9Agent2.normal_elem2_lift_cycle"
  "E64Wave9Agent2.normal_elem2_eg_lift"
  "E64Wave9Agent2.abelian_bicayley_zero_c4_c8_c16"
  "E64Wave9Agent2.abelian_bicayley_c4_c8_c16"
  "E64Wave9Agent2.index2_abelian_cayley_c4_c8_c16"
  "E64Wave9Agent2.klein_by_z2_bipartite_c4_c8_c16"
  "E64Wave9Agent2.three_involutions_prod_sq_one_c4_c8_c16"
  "E64Wave9Agent2.metabelian_subcase4b_c4_c8_c16"
  "E64Wave9Agent2.metabelian_bipartite_main_c4_c8_c16"
  "E64Wave9Agent2.metabelian_three_involutions_c4_c8_c16"
  "E64Wave9Agent2.metabelian_three_involutions_eg"
  "E64Wave9Agent2.elem2_by_metabelian_three_involutions_eg"
)

AUDIT_FILE="${TMP_DIR}/Audit.lean"
{
  echo "import Erdos64Wave9Agent2"
  for thm in "${THEOREMS[@]}"; do
    echo "#print axioms ${thm}"
  done
} > "${AUDIT_FILE}"

AXIOM_OUT="${OUT_DIR}/axioms.txt"
(
  cd "${LAKE_DIR}"
  LEAN_PATH="${TMP_DIR}:$(lake env printenv LEAN_PATH)" \
    lake env lean -DwarningAsError=true "${AUDIT_FILE}"
) | tee "${AXIOM_OUT}"

python3 - "${AXIOM_OUT}" "${SRC_FILE}" "${OUT_DIR}/lean_verification.json" << 'PYEOF'
import hashlib, json, re, sys

axiom_file, src_file, out_json = sys.argv[1], sys.argv[2], sys.argv[3]
text = open(axiom_file).read()
src_sha = hashlib.sha256(open(src_file, "rb").read()).hexdigest()

allowed = {"propext", "Classical.choice", "Quot.sound"}
axioms = {}
# Parse both "'Name' depends on axioms: [...]" (possibly multiline) and "'Name' does not depend on any axioms"
for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", text, re.S):
    name = m.group(1)
    axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
    axioms[name] = sorted(axs)
for m in re.finditer(r"'([^']+)'\s+does not depend on any axioms", text):
    axioms[m.group(1)] = []

bad = []
for name, axs in axioms.items():
    for a in axs:
        if a not in allowed:
            bad.append((name, a))

if bad:
    print(f"ERROR: Forbidden axioms detected: {bad}", file=sys.stderr)
    sys.exit(1)

if len(axioms) != 15:
    print(f"ERROR: Expected 15 audited theorems, got {len(axioms)}", file=sys.stderr)
    sys.exit(1)

report = {
    "status": "PASS",
    "module": "Erdos64Wave9Agent2",
    "theorem_count": len(axioms),
    "axioms": axioms,
    "source_sha256": {"Erdos64Wave9Agent2.lean": src_sha},
}
with open(out_json, "w") as f:
    json.dump(report, f, indent=2)
print(json.dumps(report, indent=2))
PYEOF
