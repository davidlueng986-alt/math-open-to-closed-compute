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

cp jobs/erdos64-wave11-agent1-lean/Wave11Agent1TwoCutOctave.lean "$LAKE_DIR/Wave11Agent1TwoCutOctave.lean"

cat > "$LAKE_DIR/AuditWave11Agent1.lean" << 'EOF'
import Wave11Agent1TwoCutOctave

#print axioms E64Wave11Agent1.even_stride2_octave_contains_pow2
#print axioms E64Wave11Agent1.dual_parity_odd_octave_sync
#print axioms E64Wave11Agent1.dual_parity_even_octave_sync
#print axioms E64Wave11Agent1.single_side_odd_octave_impossible_of_bound
#print axioms E64Wave11Agent1.single_side_even_octave_impossible_of_bound
#print axioms E64Wave11Agent1.menger_girth_tree_lower_bound
#print axioms E64Wave11Agent1.menger_girth_r1_r2_r3_thresholds
#print axioms E64Wave11Agent1.g5_zero_serial_edge_lip
#print axioms E64Wave11Agent1.g5_zero_serial_walk_lower_bound
#print axioms E64Wave11Agent1.g5_zero_serial_refutes_single_side_odd_octave
#print axioms E64Wave11Agent1.minimal_two_cut_side_no_nonseparating_internal_2cut
#print axioms E64Wave11Agent1.flexible_serial_chain_forces_pow2_stride1
#print axioms E64Wave11Agent1.flexible_serial_chain_forces_pow2_stride2
#print axioms E64Wave11Agent1.mod_odd_prime_chain_not_pow2
EOF

pushd "$LAKE_DIR" > /dev/null
BASE_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH=".:$BASE_PATH"
echo "=== Compiling Wave11Agent1TwoCutOctave.lean ==="
lake env lean -DwarningAsError=true -o Wave11Agent1TwoCutOctave.olean Wave11Agent1TwoCutOctave.lean
echo "=== Auditing axioms ==="
lake env lean -DwarningAsError=true AuditWave11Agent1.lean > /tmp/axioms.txt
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

fn = "Wave11Agent1TwoCutOctave.lean"
sha = hashlib.sha256(open(f"jobs/erdos64-wave11-agent1-lean/{fn}", "rb").read()).hexdigest()

summary = {
    "status": "PASS",
    "module": "E64Wave11Agent1",
    "theorem_count": len(axioms),
    "axioms": axioms,
    "source_sha256": {fn: sha},
}
with open("out/summary.json", "w") as f:
    json.dump(summary, f, indent=2)
print(json.dumps(summary, indent=2))
PY
