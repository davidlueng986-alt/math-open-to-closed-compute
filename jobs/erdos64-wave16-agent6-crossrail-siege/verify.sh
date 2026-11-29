#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(pwd)"
JOB_DIR="$ROOT_DIR/jobs/erdos64-wave16-agent6-crossrail-siege"
OUT_DIR="$ROOT_DIR/out"
mkdir -p "$OUT_DIR"

echo "=== Static audit for forbidden tokens ==="
if grep -En '\b(sorry|admit|axiom|native_decide)\b' "$JOB_DIR/Wave16Agent6CrossRail.lean"; then
  echo "FAIL: Forbidden token detected!"
  exit 1
fi
echo "Static audit PASS (zero forbidden tokens)."

cp "$JOB_DIR/Wave16Agent6CrossRail.lean" /opt/mathlib4/Wave16Agent6CrossRail.lean

echo "=== Compiling Wave16Agent6CrossRail.lean (-DwarningAsError=true) ==="
cd /opt/mathlib4
lake env lean -DwarningAsError=true Wave16Agent6CrossRail.lean

echo "=== Auditing axioms across all 15 theorems ==="
cat Wave16Agent6CrossRail.lean - << 'EOF' > /opt/mathlib4/AuditWave16Agent6.lean

#print axioms E64Wave16Agent6.complement_schedule_duality
#print axioms E64Wave16Agent6.alternating_schedule_switch_count
#print axioms E64Wave16Agent6.symmetric_unit_bridge_exact_spectrum
#print axioms E64Wave16Agent6.symmetric_unit_bridge_breaks_one_third_slope_one
#print axioms E64Wave16Agent6.bipartite_unit_bridge_exact_even_step_spectrum
#print axioms E64Wave16Agent6.bipartite_crossrail_breaks_one_third_reaches_half
#print axioms E64Wave16Agent6.general_positive_bridge_multi_slot_card
#print axioms E64Wave16Agent6.bounded_bridge_consecutive_gap
#print axioms E64Wave16Agent6.octave_contains_pow2
#print axioms E64Wave16Agent6.even_octave_contains_pow2
#print axioms E64Wave16Agent6.crossrail_two_block_gluing_H2CutSync_closure_nonbipartite
#print axioms E64Wave16Agent6.crossrail_two_block_gluing_H2CutSync_closure_bipartite
#print axioms E64Wave16Agent6.slope_one_third_barrier_avoids_pow2
#print axioms E64Wave16Agent6.control_system_pow3_separation_full_and_even
#print axioms E64Wave16Agent6.ihara_bass_dyadic_gap_moore_obstruction
EOF

lake env lean AuditWave16Agent6.lean | tee "$OUT_DIR/axioms_audit.txt"

if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$OUT_DIR/axioms_audit.txt"; then
  echo "FAIL: Non-standard axiom detected!"
  exit 1
fi

sha256sum "$JOB_DIR/Wave16Agent6CrossRail.lean" > "$OUT_DIR/source_sha256.txt"
cat "$OUT_DIR/source_sha256.txt"
echo "=== ALL 15 THEOREMS VERIFIED GREEN WITH STANDARD AXIOMS ONLY ==="
