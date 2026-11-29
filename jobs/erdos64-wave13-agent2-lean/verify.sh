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

cp jobs/erdos64-wave13-agent2-lean/Wave13Agent2DualParityDetours.lean "$LAKE_DIR/Wave13Agent2DualParityDetours.lean"

cat > "$LAKE_DIR/AuditWave13Agent2.lean" << 'EOF'
import Wave13Agent2DualParityDetours

#print axioms E64Wave13Agent2.menger_odd_distance_bound
#print axioms E64Wave13Agent2.control_lobe_family_refutes_sym_odd_octave
#print axioms E64Wave13Agent2.lobe_four_density_forces_odd_volume
#print axioms E64Wave13Agent2.naive_or_gate_counterexample
#print axioms E64Wave13Agent2.crossing_interval_misses_pow2_obstruction
#print axioms E64Wave13Agent2.asymmetric_even_octave_sync
#print axioms E64Wave13Agent2.dual_parity_octave_sync_left
#print axioms E64Wave13Agent2.dual_parity_octave_sync_right
#print axioms E64Wave13Agent2.even_octave_surplus_odd_flip_upgrade
#print axioms E64Wave13Agent2.stride_pow2_octave_contains_pow2
#print axioms E64Wave13Agent2.stride4_plus_single_mod4_breaker
#print axioms E64Wave13Agent2.stride4_breaker_forces_symmetric_odd_octave
#print axioms E64Wave13Agent2.multi_branch_interval_gap_complete
#print axioms E64Wave13Agent2.multi_branch_detours_force_symmetric_odd_octave
#print axioms E64Wave13Agent2.monotone_rail_crossing_of_girth5
#print axioms E64Wave13Agent2.monotone_rail_crossing_of_girth6
#print axioms E64Wave13Agent2.rail_detour_telescoping_increment
#print axioms E64Wave13Agent2.tight_bipartite_monotone_detour_extraction
#print axioms E64Wave13Agent2.monotone_cross_edges_force_symmetric_odd_octave
EOF

pushd "$LAKE_DIR" > /dev/null
BASE_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH=".:$BASE_PATH"
echo "=== Compiling Wave13Agent2DualParityDetours.lean (-DwarningAsError=true) ==="
lake env lean -DwarningAsError=true -o Wave13Agent2DualParityDetours.olean Wave13Agent2DualParityDetours.lean
echo "=== Auditing axioms ==="
lake env lean -DwarningAsError=true AuditWave13Agent2.lean > /tmp/axioms.txt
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

if len(axioms) != 19:
    raise SystemExit(f"Expected 19 audited declarations, got {len(axioms)}: {list(axioms.keys())}")

fn = "Wave13Agent2DualParityDetours.lean"
sha = hashlib.sha256(open(f"jobs/erdos64-wave13-agent2-lean/{fn}", "rb").read()).hexdigest()

summary = {
    "status": "PASS",
    "module": "E64Wave13Agent2",
    "theorem_count": len(axioms),
    "axioms": axioms,
    "source_sha256": {fn: sha},
}
with open("out/summary.json", "w") as f:
    json.dump(summary, f, indent=2)
print(json.dumps(summary, indent=2))
PY
