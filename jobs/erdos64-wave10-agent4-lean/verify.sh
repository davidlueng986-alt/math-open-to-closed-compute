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

for mod in Wave10Agent4NormalAbelian.lean Wave10Agent4Barbell.lean; do
  if grep -En '\b(sorry|admit|axiom|native_decide)\b' "$JOB_DIR/$mod"; then
    echo "ERROR: Forbidden keyword found in $mod"
    exit 1
  fi
done

# Module 1: Normal-Abelian Non-Injective Quotient Reduction
TMP1="$OUT_DIR/Wave10Agent4NormalAbelianCheck.lean"
cp "$JOB_DIR/Wave10Agent4NormalAbelian.lean" "$TMP1"
cat >> "$TMP1" << 'EOF'

#print axioms E64Wave10Agent4.hasPow2Cycle_of_c4
#print axioms E64Wave10Agent4.hasPow2Cycle_of_c8
#print axioms E64Wave10Agent4.hasPow2Cycle_of_c16
#print axioms E64Wave10Agent4.hasPow2Cycle_of_c32
#print axioms E64Wave10Agent4.normal_abelian_intersect_c4_or_c8
#print axioms E64Wave10Agent4.normal_abelian_same_coset_nonsquare_c4_or_c8
#print axioms E64Wave10Agent4.normal_abelian_typeI_general_c16
#print axioms E64Wave10Agent4.normal_abelian_typeI_sq_c8
#print axioms E64Wave10Agent4.normal_abelian_typeI_comm_sq_identity
#print axioms E64Wave10Agent4.normal_abelian_typeI_inv_order3_c8
#print axioms E64Wave10Agent4.normal_abelian_typeI_inv_m2_c4_or_c8
#print axioms E64Wave10Agent4.normal_abelian_typeI_inv_w16
#print axioms E64Wave10Agent4.normal_abelian_typeII_general_c16
#print axioms E64Wave10Agent4.normal_abelian_typeII_comm_order3_c8
#print axioms E64Wave10Agent4.normal_abelian_typeII_comm_w16
EOF

# Module 2: Semidirect Barbell Lift, Voltage Barbell Lift, & Unconditional Metabelian Closure
TMP2="$OUT_DIR/Wave10Agent4BarbellCheck.lean"
cp "$JOB_DIR/Wave10Agent4Barbell.lean" "$TMP2"
cat >> "$TMP2" << 'EOF'

#print axioms E64Wave10Agent4Barbell.semidirect_abelian_barbell_lift_case_comm_or_inv
#print axioms E64Wave10Agent4Barbell.semidirect_abelian_barbell_lift_case_general
#print axioms E64Wave10Agent4Barbell.semidirect_abelian_barbell_lift_master
#print axioms E64Wave10Agent4Barbell.noncayley_abelian_voltage_barbell_lift
#print axioms E64Wave10Agent4Barbell.metabelian_typeI_ord_ge7_erdos_gyarfas
EOF

ABS1="$(cd "$OUT_DIR" && pwd)/Wave10Agent4NormalAbelianCheck.lean"
ABS2="$(cd "$OUT_DIR" && pwd)/Wave10Agent4BarbellCheck.lean"
ABS_LOG="$(cd "$OUT_DIR" && pwd)/lean_axioms.log"

echo "=== Verifying Wave10Agent4NormalAbelian.lean ==="
(cd "$MATH_DIR" && lake env lean -DwarningAsError=true "$ABS1") | tee "$ABS_LOG"

echo "=== Verifying Wave10Agent4Barbell.lean ==="
(cd "$MATH_DIR" && lake env lean -DwarningAsError=true "$ABS2") | tee -a "$ABS_LOG"

python3 "$JOB_DIR/audit.py" "$ABS_LOG" "$OUT_DIR/audit_report.json"
