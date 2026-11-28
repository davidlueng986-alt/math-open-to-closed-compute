#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(pwd)"
JOB_DIR="$ROOT_DIR/jobs/erdos64-wave9-agent1-lean"
OUT_DIR="$ROOT_DIR/out"
mkdir -p "$OUT_DIR"

lean --version
LAKE_DIR="/opt/mathlib4"
echo "Detected LAKE_DIR=$LAKE_DIR"

SRC="$JOB_DIR/Erdos64Wave9Agent1.lean"
SRC_SHA256="$(sha256sum "$SRC" | awk '{print $1}')"
echo "Source SHA256: $SRC_SHA256"

# 1. Strict warning-as-error typecheck in pinned Lean 4.36.0 + Mathlib
echo "=== Step 1: Compiling Erdos64Wave9Agent1.lean (-DwarningAsError=true) ==="
(cd "$LAKE_DIR" && lake env lean -DwarningAsError=true "$SRC")
echo "COMPILE_PASS=1"

# 2. Exact axiom audit for all 15 theorems
echo "=== Step 2: Axiom Audit for All 15 Theorems ==="
AUDIT_FILE="/tmp/AuditErdos64Wave9Agent1.lean"
cp "$SRC" "$AUDIT_FILE"
cat >> "$AUDIT_FILE" << 'EOF'

#print axioms E64Wave9Agent1.two_group_voltage_lift_pow2_cycle
#print axioms E64Wave9Agent1.abelian_voltage_lift_figure_eight
#print axioms E64Wave9Agent1.generalized_petersen_has_c4_or_c8
#print axioms E64Wave9Agent1.generalized_petersen_two_group_cover_closed
#print axioms E64Wave9Agent1.abelian_cayley_has_c4
#print axioms E64Wave9Agent1.cayley_nonbacktracking_closed_walk_simple_of_girth
#print axioms E64Wave9Agent1.metabelian_three_involution_W16_prod_eq_one
#print axioms E64Wave9Agent1.metabelian_three_involution_girth9_has_c16
#print axioms E64Wave9Agent1.three_involution_W16_c2cubed_collision_collapse
#print axioms E64Wave9Agent1.metabelian_one_involution_W32_prod_eq_one
#print axioms E64Wave9Agent1.metabelian_one_involution_girth17_has_c32
#print axioms E64Wave9Agent1.generalized_dihedral_W16_prod_eq_one
#print axioms E64Wave9Agent1.generalized_dihedral_girth9_has_c16
#print axioms E64Wave9Agent1.element_pow2_order_cycle
#print axioms E64Wave9Agent1.two_involution_pow2_order_cycle
EOF

AXIOM_LOG="$OUT_DIR/axioms_raw.txt"
(cd "$LAKE_DIR" && lake env lean "$AUDIT_FILE") > "$AXIOM_LOG" 2>&1
cat "$AXIOM_LOG"

# 3. Validate axioms & emit lean_verification.json
python3 - "$SRC" "$SRC_SHA256" "$AXIOM_LOG" "$OUT_DIR/lean_verification.json" << 'PYEOF'
import json, re, sys

src_path, src_sha, axiom_log_path, out_json_path = sys.argv[1:5]
with open(src_path, "r") as f:
    src = f.read()
with open(axiom_log_path, "r") as f:
    ax_text = f.read()

# Ensure no forbidden tokens in code (outside comments)
code_no_block = re.sub(r'/-.*?-/', '', src, flags=re.S)
code_no_comments = re.sub(r'--.*', '', code_no_block)
for bad in ['sorry', 'admit', 'native_decide']:
    if re.search(rf'\b{bad}\b', code_no_comments):
        raise SystemExit(f"FORBIDDEN TOKEN IN CODE: {bad}")
if re.search(r'^\s*axiom\b', code_no_comments, flags=re.M):
    raise SystemExit("FORBIDDEN custom axiom declaration found")

allowed = {"propext", "Classical.choice", "Quot.sound"}
theorems = {}
for line in ax_text.splitlines():
    m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", line.strip())
    if m:
        thm = m.group(1)
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        bad_axs = [a for a in axs if a not in allowed]
        if bad_axs:
            raise SystemExit(f"FORBIDDEN AXIOMS in {thm}: {bad_axs}")
        theorems[thm] = axs
    m0 = re.match(r"^'([^']+)' does not depend on any axioms", line.strip())
    if m0:
        theorems[m0.group(1)] = []

if len(theorems) != 15:
    raise SystemExit(f"Expected 15 audited theorems, got {len(theorems)}: {list(theorems.keys())}")

result = {
    "status": "PASS",
    "lean_version": "4.36.0",
    "source_file": "jobs/erdos64-wave9-agent1-lean/Erdos64Wave9Agent1.lean",
    "source_sha256": src_sha,
    "theorem_count": len(theorems),
    "allowed_axioms": sorted(allowed),
    "sorry_count": 0,
    "native_decide_count": 0,
    "theorems": theorems,
}
with open(out_json_path, "w") as f:
    json.dump(result, f, indent=2)
print("=== VERIFICATION JSON ===")
print(json.dumps(result, indent=2))
PYEOF
