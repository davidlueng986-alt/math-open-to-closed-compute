#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/../.." && pwd)"
LEAN_FILE="${SCRIPT_DIR}/Erdos64Wave9Agent7.lean"
OUT_DIR="${ROOT_DIR}/out"
mkdir -p "${OUT_DIR}"

lean --version
LAKE_DIR="/opt/mathlib4"
echo "Detected LAKE_DIR=${LAKE_DIR}"

# 1. Static check for forbidden tokens (sorry, axiom, native_decide, admit)
if grep -En '\b(sorry|admit|native_decide|axiom)\b' "${LEAN_FILE}" | grep -v '^\s*--' | grep -v '^\s*/-' ; then
  echo "ERROR: Forbidden token detected in ${LEAN_FILE}"
  exit 1
fi

# 2. Compile exact source file with -DwarningAsError=true
cp "${LEAN_FILE}" "${LAKE_DIR}/Erdos64Wave9Agent7.lean"
pushd "${LAKE_DIR}" > /dev/null
echo "Compiling Erdos64Wave9Agent7.lean with -DwarningAsError=true..."
lake env lean -DwarningAsError=true Erdos64Wave9Agent7.lean
echo "Compilation PASSED with 0 errors and 0 warnings."

# 3. Axiom audit across all 26 theorems
THEOREMS=(
  "E64Wave9Agent7.SimpleCycle.ofSegmentList"
  "E64Wave9Agent7.CycleSwitchSystem.realizes_subset_sum"
  "E64Wave9Agent7.CycleSwitchSystem.realizes_downward_subset_sum"
  "E64Wave9Agent7.exists_pow2_in_double_interval"
  "E64Wave9Agent7.brown_completeness"
  "E64Wave9Agent7.dyadic_brown_upward"
  "E64Wave9Agent7.dyadic_brown_even_upward"
  "E64Wave9Agent7.dyadic_brown_downward"
  "E64Wave9Agent7.dyadic_brown_even_downward"
  "E64Wave9Agent7.dyadic_mod3_forcing"
  "E64Wave9Agent7.dyadic_mod5_forcing"
  "E64Wave9Agent7.dyadic_mod7_forcing"
  "E64Wave9Agent7.dyadic_mod_pow2_forcing"
  "E64Wave9Agent7.dyadic_mod12_forcing"
  "E64Wave9Agent7.odd_prime_modular_barrier"
  "E64Wave9Agent7.mod4_two_modular_barrier"
  "E64Wave9Agent7.necklace_dyadic_brown_closure"
  "E64Wave9Agent7.disjoint_detour_dyadic_brown_closure"
  "E64Wave9Agent7.c6_adjacent_necklace_even_closure"
  "E64Wave9Agent7.c6_two_dist2_ports_unconditional_closure"
  "E64Wave9Agent7.c10_adjacent_necklace_mod4_closure"
  "E64Wave9Agent7.c14_adjacent_necklace_mod6_closure"
  "E64Wave9Agent7.c5_mixed_necklace_closure"
  "E64Wave9Agent7.igraph_has_pow2_cycle"
  "E64Wave9Agent7.generalized_petersen_has_pow2_cycle"
  "E64Wave9Agent7.abelian_cubic_cayley_has_c4"
)

cp Erdos64Wave9Agent7.lean AuditWave9Agent7.lean
echo "" >> AuditWave9Agent7.lean
for thm in "${THEOREMS[@]}"; do
  echo "#print axioms ${thm}" >> AuditWave9Agent7.lean
done

echo "Running axiom audit on all 26 theorems..."
lake env lean AuditWave9Agent7.lean 2>&1 | tee "${OUT_DIR}/axioms_raw.txt"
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

assert len(axioms) == 26, f"Expected 26 theorems, got {len(axioms)}"
for name, axs in axioms.items():
    bad = [a for a in axs if a not in allowed]
    assert not bad, f"Disallowed axioms in {name}: {bad}"

sha = hashlib.sha256(open(lean_path, "rb").read()).hexdigest()
res = {
    "status": "PASS",
    "module": "Erdos64Wave9Agent7",
    "theorem_count": len(axioms),
    "axioms": axioms,
    "source_sha256": {"Erdos64Wave9Agent7.lean": sha},
}
open(out_path, "w").write(json.dumps(res, indent=2) + "\n")
print(json.dumps(res, indent=2))
PYEOF
