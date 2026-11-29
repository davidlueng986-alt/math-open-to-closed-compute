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

cp jobs/erdos64-wave14-agent5-lean/Wave14Agent5Branch1WallBreak.lean "$LAKE_DIR/Wave14Agent5Branch1WallBreak.lean"

echo "=== Running exact Gap B1 layered-lobe verifier & generating Wave14Agent5Certs.lean ==="
python3 jobs/erdos64-wave14-agent5-lean/verify_certs.py "$LAKE_DIR/Wave14Agent5Certs.lean" out/b1_layered_obstructions.json

cat > "$LAKE_DIR/AuditWave14Agent5.lean" << 'EOF'
import Wave14Agent5Branch1WallBreak
import Wave14Agent5Certs

#print axioms E64Wave14Agent5.layered_bipartite_edge_balance
#print axioms E64Wave14Agent5.layered_bipartite_alternating_cut
#print axioms E64Wave14Agent5.layered_window_pigeonhole_width5
#print axioms E64Wave14Agent5.lobe_bipartite_core_four_density_volume
#print axioms E64Wave14Agent5.checkRootCert_sound
#print axioms E64Wave14Agent5.width3_e3_no_c4_c8_free
#print axioms E64Wave14Agent5.width3_e4_no_c4_c8_free
#print axioms E64Wave14Agent5.width3_e5_no_c4_c8_free
#print axioms E64Wave14Agent5.width3_e6_no_c4_c8_free
#print axioms E64Wave14Agent5.width3_all_cuts_no_c4_c8_free
#print axioms E64Wave14Agent5.width4_bfs_e4_no_c4_c8_free
#print axioms E64Wave14Agent5.shortest_path_monotone_shift_lower_bound
#print axioms E64Wave14Agent5.crossing_pair_detour_increment
#print axioms E64Wave14Agent5.general_slack_automatic_rail_disjointness
#print axioms E64Wave14Agent5.plateau_two_value_extraction
#print axioms E64Wave14Agent5.general_slack_monotone_detour_extraction
#print axioms E64Wave14Agent5.general_slack_monotone_forces_symmetric_odd_octave
#print axioms E64Wave14Agent5.dual_rail_interleaved_slope_one_third_sharp
#print axioms E64Wave14Agent5.dual_rail_pigeonhole_detour_extraction
#print axioms E64Wave14Agent5.dual_rail_block_pigeonhole_extraction
#print axioms E64Wave14Agent5.cross_rail_bridge_detour_increment
EOF

pushd "$LAKE_DIR" > /dev/null
BASE_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH=".:$BASE_PATH"
echo "=== Compiling Wave14Agent5Branch1WallBreak.lean (-DwarningAsError=true) ==="
lake env lean -DwarningAsError=true -o Wave14Agent5Branch1WallBreak.olean Wave14Agent5Branch1WallBreak.lean
echo "=== Compiling Wave14Agent5Certs.lean (-DwarningAsError=true, kernel rfl) ==="
lake env lean -DwarningAsError=true -o Wave14Agent5Certs.olean Wave14Agent5Certs.lean
echo "=== Auditing axioms ==="
lake env lean -DwarningAsError=true AuditWave14Agent5.lean > /tmp/axioms.txt
popd > /dev/null

cat /tmp/axioms.txt
cp /tmp/axioms.txt out/axioms.txt

python3 - << 'PY'
import json, hashlib, re

with open("out/axioms.txt") as f:
    raw_lines = f.read().splitlines()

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

if len(axioms) != 21:
    raise SystemExit(f"Expected 21 audited declarations, got {len(axioms)}: {list(axioms.keys())}")

fn = "Wave14Agent5Branch1WallBreak.lean"
sha = hashlib.sha256(open(f"jobs/erdos64-wave14-agent5-lean/{fn}", "rb").read()).hexdigest()
with open("out/b1_layered_obstructions.json") as f:
    b1_obs = json.load(f)

summary = {
    "status": "PASS",
    "module": "E64Wave14Agent5",
    "theorem_count": len(axioms),
    "axioms": axioms,
    "b1_layered_obstructions": b1_obs,
    "source_sha256": {fn: sha},
}
with open("out/summary.json", "w") as f:
    json.dump(summary, f, indent=2)
print(json.dumps(summary, indent=2))
PY
