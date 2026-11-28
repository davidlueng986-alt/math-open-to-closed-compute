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

TMP_LEAN="$OUT_DIR/Wave10Agent8MetabelianClosureCheck.lean"
cp "$JOB_DIR/Wave10Agent8MetabelianClosure.lean" "$TMP_LEAN"
cat >> "$TMP_LEAN" << 'EOF'

#print axioms E64Wave10Agent8.hasPow2_of_c4
#print axioms E64Wave10Agent8.hasPow2_of_c8
#print axioms E64Wave10Agent8.hasPow2_of_c16
#print axioms E64Wave10Agent8.comm_mem_derived
#print axioms E64Wave10Agent8.conj_mem_derived
#print axioms E64Wave10Agent8.cycle_of_word
#print axioms E64Wave10Agent8.metabelian_involution_in_derived_sq_eq_one
#print axioms E64Wave10Agent8.ThreeInvol.three_invol_no_c3_of_no_c4
#print axioms E64Wave10Agent8.ThreeInvol.three_invol_no_c5_of_no_c4_c8
#print axioms E64Wave10Agent8.ThreeInvol.three_invol_dihedral_len6_forces_c4_or_c8
#print axioms E64Wave10Agent8.ThreeInvol.three_invol_abc_sq_commutes
#print axioms E64Wave10Agent8.ThreeInvol.three_invol_two_len6_forces_c4_or_c8
#print axioms E64Wave10Agent8.ThreeInvol.three_invol_gen_dihedral_c4_c8_or_c16
#print axioms E64Wave10Agent8.ThreeInvol.three_invol_metabelian_w1_eq_one
#print axioms E64Wave10Agent8.ThreeInvol.three_invol_metabelian_no_c7_of_no_c4_c8
#print axioms E64Wave10Agent8.ThreeInvol.all_three_involution_metabelian_cayley_c4_c8_or_c16
#print axioms E64Wave10Agent8.ThreeInvol.all_three_involution_metabelian_cayley_erdos_gyarfas
#print axioms E64Wave10Agent8.type1_ab_abab_impossible
#print axioms E64Wave10Agent8.type1_len5_conjugacy_forces_comm
#print axioms E64Wave10Agent8.type1_len6_conjugacy_forces_a_pow8
#print axioms E64Wave10Agent8.type3_metabelian_w16_eq_one
EOF

if grep -En '\b(sorry|admit|axiom|native_decide)\b' "$JOB_DIR/Wave10Agent8MetabelianClosure.lean"; then
  echo "ERROR: Forbidden keyword found in Wave10Agent8MetabelianClosure.lean"
  exit 1
fi

ABS_TMP="$(cd "$OUT_DIR" && pwd)/Wave10Agent8MetabelianClosureCheck.lean"
ABS_LOG="$(cd "$OUT_DIR" && pwd)/lean_axioms.log"

(cd "$MATH_DIR" && lake env lean -DwarningAsError=true "$ABS_TMP") | tee "$ABS_LOG"
python3 "$JOB_DIR/audit.py" "$ABS_LOG" "$OUT_DIR/audit_report.json"
