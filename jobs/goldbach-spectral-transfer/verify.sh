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

cp jobs/goldbach-spectral-transfer/GoldbachSpectralTransfer.lean "$LAKE_DIR/GoldbachSpectralTransfer.lean"

cat > "$LAKE_DIR/AuditGoldbachSpectralTransfer.lean" << 'EOF'
import GoldbachSpectralTransfer

#print axioms GoldbachSpectralTransfer.detH_adjugate_identity
#print axioms GoldbachSpectralTransfer.detH_gcd_dvd_H
#print axioms GoldbachSpectralTransfer.detH_dvd_w1_imp_dvd_w2
#print axioms GoldbachSpectralTransfer.detH_primitive_mark_iff
#print axioms GoldbachSpectralTransfer.detH_bad_mark_impossible_of_dvd_z2
#print axioms GoldbachSpectralTransfer.detH_bad_mark_unique_residue
#print axioms GoldbachSpectralTransfer.shared_projective_line_dvd_det
#print axioms GoldbachSpectralTransfer.shared_prime_set_prod_dvd_det
#print axioms GoldbachSpectralTransfer.projective_line_fiber_card
#print axioms GoldbachSpectralTransfer.unit_reflect_coprime_iff
#print axioms GoldbachSpectralTransfer.unit_restrict_dirichlet_conv
#print axioms GoldbachSpectralTransfer.covered_positivity_cancellation
#print axioms GoldbachSpectralTransfer.reflection_energy_conservation
#print axioms GoldbachSpectralTransfer.reflection_inner_product_asymmetry
#print axioms GoldbachSpectralTransfer.reflection_principal_decomposition
#print axioms GoldbachSpectralTransfer.odd_real_char_forbids_equal_sign_sum
#print axioms GoldbachSpectralTransfer.singular_series_factor_lt_one
EOF

pushd "$LAKE_DIR" > /dev/null
BASE_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH=".:$BASE_PATH"
echo "=== Compiling GoldbachSpectralTransfer.lean (-DwarningAsError=true) ==="
lake env lean -DwarningAsError=true -o GoldbachSpectralTransfer.olean GoldbachSpectralTransfer.lean
echo "=== Auditing axioms (17 theorems) ==="
lake env lean -DwarningAsError=true AuditGoldbachSpectralTransfer.lean > /tmp/axioms.txt
popd > /dev/null

cat /tmp/axioms.txt
cp /tmp/axioms.txt out/axioms.txt

echo "=== Running Python verification suite ==="
python3 jobs/goldbach-spectral-transfer/verify_goldbach_spectral.py | tee out/python_verification.json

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

if len(axioms) != 17:
    raise SystemExit(f"Expected 17 audited declarations, got {len(axioms)}")

sha = hashlib.sha256(open("jobs/goldbach-spectral-transfer/GoldbachSpectralTransfer.lean", "rb").read()).hexdigest()
summary = {
    "status": "PASS",
    "module": "GoldbachSpectralTransfer",
    "theorem_count": len(axioms),
    "axioms": axioms,
    "source_sha256": sha,
}
with open("out/summary.json", "w") as f:
    json.dump(summary, f, indent=2)
print(json.dumps(summary, indent=2))
PY
