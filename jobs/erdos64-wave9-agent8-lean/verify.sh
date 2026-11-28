#!/usr/bin/env bash
set -euo pipefail

JOB_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT_DIR="out"
mkdir -p "$OUT_DIR"

lean --version

MATH_DIR=""
for cand in /opt/mathlib /opt/lean /opt/math-project /opt/lean-project /opt/mathlib4 /workspace; do
  if [ -f "$cand/lakefile.toml" ] || [ -f "$cand/lakefile.lean" ]; then
    MATH_DIR="$cand"
    break
  fi
done
if [ -z "$MATH_DIR" ]; then
  LAKEFILE="$(find /opt /root /home -maxdepth 4 \( -name lakefile.toml -o -name lakefile.lean \) 2>/dev/null | head -n 1 || true)"
  if [ -n "$LAKEFILE" ]; then
    MATH_DIR="$(dirname "$LAKEFILE")"
  fi
fi
if [ -z "$MATH_DIR" ]; then
  echo "ERROR: Could not locate Mathlib Lake workspace in container"
  exit 1
fi
echo "Using Mathlib workspace: $MATH_DIR"

TMP_LEAN="$OUT_DIR/Wave9Agent8Index2AbelianCayleyCheck.lean"
cp "$JOB_DIR/Wave9Agent8Index2AbelianCayley.lean" "$TMP_LEAN"
cat >> "$TMP_LEAN" << 'EOF'

#print axioms E64Wave9Agent8.hasPow2Cycle_of_c4
#print axioms E64Wave9Agent8.hasPow2Cycle_of_c8
#print axioms E64Wave9Agent8.hasPow2Cycle_of_c16
#print axioms E64Wave9Agent8.dyadic_interval_contains_pow2
#print axioms E64Wave9Agent8.commuting_pair_has_c4
#print axioms E64Wave9Agent8.abelian_cayley_has_c4
#print axioms E64Wave9Agent8.normal_abelian_commutator_c4_or_c8
#print axioms E64Wave9Agent8.normal_abelian_intersect_erdos_gyarfas
#print axioms E64Wave9Agent8.index2_subcase3a_three_involutions
#print axioms E64Wave9Agent8.index2_subcase3bi_two_noninvolutions
#print axioms E64Wave9Agent8.index2_subcase3bii_noninvolution_and_involution
#print axioms E64Wave9Agent8.index2_subgroup_normal
#print axioms E64Wave9Agent8.index2_abelian_cayley_c4_c8_or_c16
#print axioms E64Wave9Agent8.index2_abelian_cayley_erdos_gyarfas
#print axioms E64Wave9Agent8.dihedral_cayley_erdos_gyarfas
#print axioms E64Wave9Agent8.generalized_dihedral_cayley_erdos_gyarfas
#print axioms E64Wave9Agent8.bicayley_abelian_has_c4_c8_or_c16
#print axioms E64Wave9Agent8.sharpness_z23_no_c4_relations
#print axioms E64Wave9Agent8.sharpness_z23_no_c8_relations
#print axioms E64Wave9Agent8.sharpness_z23_has_c16
EOF

if grep -En '\b(sorry|admit|axiom|native_decide)\b' "$JOB_DIR/Wave9Agent8Index2AbelianCayley.lean"; then
  echo "ERROR: Forbidden keyword found in Wave9Agent8Index2AbelianCayley.lean"
  exit 1
fi

ABS_TMP="$(cd "$OUT_DIR" && pwd)/Wave9Agent8Index2AbelianCayleyCheck.lean"
ABS_LOG="$(cd "$OUT_DIR" && pwd)/lean_axioms.log"

(cd "$MATH_DIR" && lake env lean -DwarningAsError=true "$ABS_TMP") | tee "$ABS_LOG"
python3 "$JOB_DIR/audit.py" "$ABS_LOG" "$OUT_DIR/audit_report.json"
