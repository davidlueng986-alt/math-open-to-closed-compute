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

cp jobs/erdos64-wave12-agent1-lean/Wave12Agent1PowerFreeMengerSlack.lean "$LAKE_DIR/Wave12Agent1PowerFreeMengerSlack.lean"

echo "=== Running exact 3-rail S<=3 obstruction verifier & generating Wave12Agent1Certs.lean ==="
python3 jobs/erdos64-wave12-agent1-lean/verify_certs.py "$LAKE_DIR/Wave12Agent1Certs.lean" out/tube_obstructions.json

cat > "$LAKE_DIR/AuditWave12Agent1.lean" << 'EOF'
import Wave12Agent1PowerFreeMengerSlack
import Wave12Agent1Certs

#print axioms E64Wave12Agent1.rail_edge_index_jump_bound
#print axioms E64Wave12Agent1.no_same_rail_chord_of_slack_le_two
#print axioms E64Wave12Agent1.interior_layer_no_cap_edge
#print axioms E64Wave12Agent1.pigeonhole_clean_window
#print axioms E64Wave12Agent1.menger_slack_from_window_obstruction
#print axioms E64Wave12Agent1.power_free_menger_slack_ge_plus2
#print axioms E64Wave12Agent1.power_free_menger_slack_ge_plus3
#print axioms E64Wave12Agent1.power_free_menger_slack_odd_threshold
#print axioms E64Wave12Agent1.checkCert_sound
#print axioms E64Wave12Agent1.tight_tube_s000_no_power_free_matching
#print axioms E64Wave12Agent1.even_stride2_octave_contains_pow2
#print axioms E64Wave12Agent1.stride2_minkowski_sum
#print axioms E64Wave12Agent1.asymmetric_odd_octave_sync
#print axioms E64Wave12Agent1.symmetric_odd_octave_sync
#print axioms E64Wave12Agent1.symmetric_even_octave_sync
#print axioms E64Wave12Agent1.bipartite_near2_ports_opposite_parity
#print axioms E64Wave12Agent1.brown_complete_subset_sums
#print axioms E64Wave12Agent1.brown_complete_detours_force_stride2_interval
#print axioms E64Wave12Agent1.brown_complete_detours_force_symmetric_odd_octave
#print axioms E64Wave12Agent1.symmetric_odd_octave_rescues_g5_tight_regime
EOF

pushd "$LAKE_DIR" > /dev/null
BASE_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH=".:$BASE_PATH"
echo "=== Compiling Wave12Agent1PowerFreeMengerSlack.lean (-DwarningAsError=true) ==="
lake env lean -DwarningAsError=true -o Wave12Agent1PowerFreeMengerSlack.olean Wave12Agent1PowerFreeMengerSlack.lean
echo "=== Compiling Wave12Agent1Certs.lean (-DwarningAsError=true, kernel rfl) ==="
lake env lean -DwarningAsError=true -o Wave12Agent1Certs.olean Wave12Agent1Certs.lean
echo "=== Auditing axioms ==="
lake env lean -DwarningAsError=true AuditWave12Agent1.lean > /tmp/axioms.txt
popd > /dev/null

cat /tmp/axioms.txt
cp /tmp/axioms.txt out/axioms.txt

python3 - << 'PY'
import json, hashlib, re

with open("out/axioms.txt") as f:
    raw_lines = f.read().splitlines()

# Join wrapped multi-line '#print axioms' outputs cleanly
merged = []
for line in raw_lines:
    if line.startswith("'") or not merged:
        merged.append(line.strip())
    else:
        merged[-1] += " " + line.strip()

axioms = {}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for line in merged:
    m = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
    if m:
        name = m.group(1)
        ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
        for a in ax_list:
            if a not in allowed:
                raise SystemExit(f"FORBIDDEN AXIOM {a} in {name}")
        axioms[name] = sorted(ax_list)
    elif "does not depend on any axioms" in line:
        m2 = re.match(r"'([^']+)' does not depend on any axioms", line)
        if m2:
            axioms[m2.group(1)] = []

if len(axioms) != 20:
    raise SystemExit(f"Expected 20 audited declarations, got {len(axioms)}: {list(axioms.keys())}")

fn = "Wave12Agent1PowerFreeMengerSlack.lean"
sha = hashlib.sha256(open(f"jobs/erdos64-wave12-agent1-lean/{fn}", "rb").read()).hexdigest()
with open("out/tube_obstructions.json") as f:
    tube_obs = json.load(f)

summary = {
    "status": "PASS",
    "module": "E64Wave12Agent1",
    "theorem_count": len(axioms),
    "axioms": axioms,
    "tube_obstructions_S_le_3": tube_obs,
    "source_sha256": {fn: sha},
}
with open("out/summary.json", "w") as f:
    json.dump(summary, f, indent=2)
print(json.dumps(summary, indent=2))
PY
