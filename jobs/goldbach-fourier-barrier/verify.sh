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

cp jobs/goldbach-fourier-barrier/GoldbachFourierBarrier.lean "$LAKE_DIR/GoldbachFourierBarrier.lean"

cat > "$LAKE_DIR/AuditGoldbachFourierBarrier.lean" << 'EOF'
import GoldbachFourierBarrier

#print axioms GoldbachFourierBarrier.refl_decomp
#print axioms GoldbachFourierBarrier.refl_orthogonal
#print axioms GoldbachFourierBarrier.refl_pythagoras
#print axioms GoldbachFourierBarrier.goldbachConv_eq_even_sub_odd
#print axioms GoldbachFourierBarrier.goldbachConv_primeIndicator_pos_iff
#print axioms GoldbachFourierBarrier.hasPair_iff_even_gt_odd
#print axioms GoldbachFourierBarrier.hasPair_iff_odd_lt_half_l2
#print axioms GoldbachFourierBarrier.goldbachConv_transference
#print axioms GoldbachFourierBarrier.dft_sq_sum
#print axioms GoldbachFourierBarrier.fourier_phase_asymmetry
#print axioms GoldbachFourierBarrier.parseval_zmod
#print axioms GoldbachFourierBarrier.hasPair_iff_fourier_im_lt_half_parseval
#print axioms GoldbachFourierBarrier.cayley_trace_sq
#print axioms GoldbachFourierBarrier.hasPair_iff_cayley_trace_pos
#print axioms GoldbachFourierBarrier.pairedSet_card
#print axioms GoldbachFourierBarrier.pairedSet_disjoint_neg
#print axioms GoldbachFourierBarrier.pairedSet_zero_goldbach
#print axioms GoldbachFourierBarrier.pairedSet_energy_saturation
#print axioms GoldbachFourierBarrier.pairedSet_dft_re_invariant
#print axioms GoldbachFourierBarrier.pairedSet_dft_im_rademacher
#print axioms GoldbachFourierBarrier.rademacher_second_moment
EOF

pushd "$LAKE_DIR" > /dev/null
BASE_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH=".:$BASE_PATH"
echo "=== Compiling GoldbachFourierBarrier.lean ==="
lake env lean -DwarningAsError=true -o GoldbachFourierBarrier.olean GoldbachFourierBarrier.lean
echo "=== Auditing axioms ==="
lake env lean -DwarningAsError=true AuditGoldbachFourierBarrier.lean > /tmp/axioms.txt
popd > /dev/null

cat /tmp/axioms.txt
cp /tmp/axioms.txt out/axioms.txt

echo "=== Running Python Fourier & Rademacher barrier verification ==="
python3 jobs/goldbach-fourier-barrier/verify_goldbach_fourier_barrier.py > out/python_verification.json
cat out/python_verification.json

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

sha = hashlib.sha256(open("jobs/goldbach-fourier-barrier/GoldbachFourierBarrier.lean", "rb").read()).hexdigest()
summary = {
    "status": "PASS",
    "module": "GoldbachFourierBarrier",
    "theorem_count": len(axioms),
    "axioms": axioms,
    "source_sha256": sha,
}
with open("out/summary.json", "w") as f:
    json.dump(summary, f, indent=2)
print(json.dumps(summary, indent=2))
PY
