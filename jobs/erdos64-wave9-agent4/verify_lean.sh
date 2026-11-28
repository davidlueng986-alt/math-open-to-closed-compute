#!/usr/bin/env bash
set -euo pipefail

mkdir -p out
SRC_DIR="$(pwd)/jobs/erdos64-wave9-agent4"
OUT_DIR="$(pwd)/out"

echo "=== Lean version ==="
lean --version
echo "=== Source SHA256 ==="
sha256sum "$SRC_DIR"/Wave9Agent4Core.lean "$SRC_DIR"/Wave9Agent4C5.lean "$SRC_DIR"/Wave9Agent4C6.lean "$SRC_DIR"/Wave9Agent4Main.lean | tee "$OUT_DIR/lean_sha256.txt"

WORK_DIR="/tmp/e64_wave9_agent4_build"
rm -rf "$WORK_DIR"
mkdir -p "$WORK_DIR"
cp "$SRC_DIR"/Wave9Agent4Core.lean "$SRC_DIR"/Wave9Agent4C5.lean "$SRC_DIR"/Wave9Agent4C6.lean "$SRC_DIR"/Wave9Agent4Main.lean "$WORK_DIR/"

MATHLIB_LEAN_PATH="$(cd /opt/mathlib4 && lake env printenv LEAN_PATH)"
export LEAN_PATH="$WORK_DIR:$MATHLIB_LEAN_PATH"
cd "$WORK_DIR"

echo "=== Compiling Wave9Agent4Core.lean (-DwarningAsError=true) ==="
lean --root="$WORK_DIR" -DwarningAsError=true -o "$WORK_DIR/Wave9Agent4Core.olean" "$WORK_DIR/Wave9Agent4Core.lean"
echo "=== Compiling Wave9Agent4C5.lean (-DwarningAsError=true) ==="
lean --root="$WORK_DIR" -DwarningAsError=true -o "$WORK_DIR/Wave9Agent4C5.olean" "$WORK_DIR/Wave9Agent4C5.lean"
echo "=== Compiling Wave9Agent4C6.lean (-DwarningAsError=true) ==="
lean --root="$WORK_DIR" -DwarningAsError=true -o "$WORK_DIR/Wave9Agent4C6.olean" "$WORK_DIR/Wave9Agent4C6.lean"
echo "=== Compiling Wave9Agent4Main.lean (-DwarningAsError=true) ==="
lean --root="$WORK_DIR" -DwarningAsError=true -o "$WORK_DIR/Wave9Agent4Main.olean" "$WORK_DIR/Wave9Agent4Main.lean"

cat > "$WORK_DIR/AuditAxioms.lean" << 'EOF'
import Wave9Agent4Main

#print axioms E64Wave9Agent4.dyadic_in_doubling_interval
#print axioms E64Wave9Agent4.frob_3_1
#print axioms E64Wave9Agent4.frob_4_2
#print axioms E64Wave9Agent4.frob_8_6_4
#print axioms E64Wave9Agent4.frob_10_6_2
#print axioms E64Wave9Agent4.frob_12_6_2
#print axioms E64Wave9Agent4.factor_cycle_lift_simple
#print axioms E64Wave9Agent4.bipartite_cycle_even
#print axioms E64Wave9Agent4.first_return_minimal
#print axioms E64Wave9Agent4.c5_no_chord
#print axioms E64Wave9Agent4.c5_no_parallel
#print axioms E64Wave9Agent4.c5_no_quotient_c4
#print axioms E64Wave9Agent4.c5_schedule_1112_dyadic_all_r
#print axioms E64Wave9Agent4.erdos_gyarfas_c5_factor
#print axioms E64Wave9Agent4.bip_c6_no_chord
#print axioms E64Wave9Agent4.bip_c6_dist2_parallel_c8
#print axioms E64Wave9Agent4.bip_c6_schedule_12_dyadic_all_r
#print axioms E64Wave9Agent4.erdos_gyarfas_bip_c6_factor
#print axioms E64Wave9Agent4.bip_c10_schedule_123_dyadic_all_r
#print axioms E64Wave9Agent4.bip_c12_schedule_135_dyadic_all_r
#print axioms E64Wave9Agent4.bip_c14_schedule_1416_dyadic_all_r
#print axioms E64Wave9Agent4.erdos_gyarfas_bip_c14_girth14
EOF

echo "=== Transitive Axiom Audit (22 theorems) ==="
lean --root="$WORK_DIR" "$WORK_DIR/AuditAxioms.lean" | tee "$OUT_DIR/lean_axioms.txt"

if grep -E "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|native_decide" "$OUT_DIR/lean_axioms.txt"; then
  echo "FAIL: Forbidden axiom detected!"
  exit 1
fi

COUNT=$(grep -cE "depends on axioms:|does not depend on any axioms" "$OUT_DIR/lean_axioms.txt" || true)
echo "=== Verified theorem axiom entries: $COUNT / 22 ==="
if [ "$COUNT" -lt 22 ]; then
  echo "FAIL: Expected 22 theorem axiom entries, got $COUNT"
  exit 1
fi
echo "ALL 22 THEOREMS VERIFIED WITH ZERO WARNINGS, ZERO sorryAx, STANDARD AXIOMS ONLY."
