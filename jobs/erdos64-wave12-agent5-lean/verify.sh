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

cp jobs/erdos64-wave12-agent5-lean/Wave12Agent5ChainExclusion.lean "$LAKE_DIR/Wave12Agent5ChainExclusion.lean"

cat > "$LAKE_DIR/AuditWave12Agent5.lean" << 'EOF'
import Wave12Agent5ChainExclusion

#print axioms E64Wave12Agent5.subsetSum_bounded_gap
#print axioms E64Wave12Agent5.subsetSum_prefix_dominant_complete
#print axioms E64Wave12Agent5.frobenius_two_step_complete_interval
#print axioms E64Wave12Agent5.dyadic_stride_octave_contains_pow2
#print axioms E64Wave12Agent5.mixed_chain_dyadic_stride_forces_pow2
#print axioms E64Wave12Agent5.mixed_two_scale_chain_forces_pow2
#print axioms E64Wave12Agent5.odd_mod_stride_hits_pow2
#print axioms E64Wave12Agent5.mod3_stride_hits_pow2
#print axioms E64Wave12Agent5.mod5_stride_hits_pow2
#print axioms E64Wave12Agent5.rigid_chain_pigeonhole_zero_mod_subchain
#print axioms E64Wave12Agent5.rigid_odd_prime_contraction_preserves_non_pow2
#print axioms E64Wave12Agent5.rigid_dyadic_misaligned_not_pow2
#print axioms E64Wave12Agent5.rigid_dyadic_contraction_preserves_non_pow2
#print axioms E64Wave12Agent5.rigid_octave_slack_contraction_preserves_non_pow2
EOF

pushd "$LAKE_DIR" > /dev/null
BASE_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH=".:$BASE_PATH"
echo "=== Compiling Wave12Agent5ChainExclusion.lean ==="
lake env lean -DwarningAsError=true -o Wave12Agent5ChainExclusion.olean Wave12Agent5ChainExclusion.lean
echo "=== Auditing axioms ==="
lake env lean -DwarningAsError=true AuditWave12Agent5.lean > /tmp/axioms.txt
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
    elif "does not depend on any axioms" in line:
        m2 = re.match(r"'([^']+)' does not depend on any axioms", line.strip())
        if m2:
            axioms[m2.group(1)] = []

if len(axioms) != 14:
    raise SystemExit(f"Expected 14 audited declarations, got {len(axioms)}")

fn = "Wave12Agent5ChainExclusion.lean"
sha = hashlib.sha256(open(f"jobs/erdos64-wave12-agent5-lean/{fn}", "rb").read()).hexdigest()

summary = {
    "status": "PASS",
    "module": "E64Wave12Agent5",
    "theorem_count": len(axioms),
    "axioms": axioms,
    "source_sha256": {fn: sha},
}
with open("out/summary.json", "w") as f:
    json.dump(summary, f, indent=2)
print(json.dumps(summary, indent=2))
PY
