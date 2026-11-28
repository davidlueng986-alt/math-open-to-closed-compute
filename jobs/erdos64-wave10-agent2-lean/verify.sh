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

TMP_LEAN="$OUT_DIR/Wave10Agent2MetabelianCheck.lean"
cp "$JOB_DIR/Wave10Agent2Metabelian.lean" "$TMP_LEAN"
cat >> "$TMP_LEAN" << 'EOF'

#print axioms E64Wave10Agent2.hasPow2Cycle_of_c4
#print axioms E64Wave10Agent2.hasPow2Cycle_of_c8
#print axioms E64Wave10Agent2.hasPow2Cycle_of_c16
#print axioms E64Wave10Agent2.hasPow2Cycle_of_c32
#print axioms E64Wave10Agent2.inv3_cayley_c4_of_word4
#print axioms E64Wave10Agent2.inv3_c4_of_abab
#print axioms E64Wave10Agent2.inv3_c4_of_abac
#print axioms E64Wave10Agent2.inv3_c4_of_abcb
#print axioms E64Wave10Agent2.inv3_c4_of_abc_eq_one
#print axioms E64Wave10Agent2.inv3_cayley_c4_or_c8_of_word8
#print axioms E64Wave10Agent2.inv3_cayley_c4_or_c8_of_order4
#print axioms E64Wave10Agent2.metabelian_w16_eq_one
#print axioms E64Wave10Agent2.inv3_c4_or_c8_of_ababac
#print axioms E64Wave10Agent2.inv3_c4_c8_or_c16_of_abcabc
#print axioms E64Wave10Agent2.inv3_c4_or_c8_of_abcabcb
#print axioms E64Wave10Agent2.inv3_triple_commute_forces_c4_or_c8
#print axioms E64Wave10Agent2.metabelian_w16_cycle_or_commute
#print axioms E64Wave10Agent2.metabelian_3inv_has_c4_c8_or_c16
#print axioms E64Wave10Agent2.metabelian_3inv_erdos_gyarfas
#print axioms E64Wave10Agent2.metabelian_1inv_base_invert
#print axioms E64Wave10Agent2.metabelian_1inv_conj_invert
#print axioms E64Wave10Agent2.metabelian_1inv_involution_law
#print axioms E64Wave10Agent2.metabelian_1inv_w14_eq_one
#print axioms E64Wave10Agent2.metabelian_1inv_w32_eq_one
EOF

if grep -En '\b(sorry|admit|axiom|native_decide)\b' "$JOB_DIR/Wave10Agent2Metabelian.lean"; then
  echo "ERROR: Forbidden keyword found in Wave10Agent2Metabelian.lean"
  exit 1
fi

ABS_TMP="$(cd "$OUT_DIR" && pwd)/Wave10Agent2MetabelianCheck.lean"
ABS_LOG="$(cd "$OUT_DIR" && pwd)/lean_axioms.log"

(cd "$MATH_DIR" && lake env lean -DwarningAsError=true "$ABS_TMP") | tee "$ABS_LOG"
python3 "$JOB_DIR/audit.py" "$ABS_LOG" "$OUT_DIR/audit_report.json"
