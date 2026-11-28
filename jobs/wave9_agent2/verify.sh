#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(pwd)"
JOB_DIR="$REPO_ROOT/jobs/wave9_agent2"
OUT_DIR="$REPO_ROOT/out"
mkdir -p "$OUT_DIR"

lean --version

if [ -d "/opt/mathlib4" ]; then
  LAKE_DIR="/opt/mathlib4"
elif [ -d "/root/mathlib4" ]; then
  LAKE_DIR="/root/mathlib4"
else
  echo "ERROR: Cannot find Mathlib4 Lake directory" >&2
  exit 1
fi
echo "Detected LAKE_DIR=$LAKE_DIR"

MODULES=(Wave9A2Core Wave9A2BiCayley Wave9A2Klein Wave9A2MetabelianA Erdos64Wave9Agent2)

# Static hygiene check (stripping Lean comments first): forbid sorry, admit, native_decide
python3 - "$JOB_DIR" "${MODULES[@]}" << 'PYCHK'
import os, re, sys
job_dir, mods = sys.argv[1], sys.argv[2:]
for m in mods:
    p = os.path.join(job_dir, f"{m}.lean")
    s = open(p, "r", encoding="utf-8").read()
    s = re.sub(r'/-.*?-/', '', s, flags=re.S)
    s = re.sub(r'--[^\n]*', '', s)
    bad = re.findall(r'\b(sorry|admit|native_decide)\b', s)
    if bad:
        raise SystemExit(f"ERROR: Forbidden tokens in {p}: {bad}")
print("Static hygiene check: PASS (zero sorry/admit/native_decide across all 5 modules)")
PYCHK

for m in "${MODULES[@]}"; do
  cp "$JOB_DIR/${m}.lean" "$LAKE_DIR/${m}.lean"
done

cat > "$LAKE_DIR/AuditWave9Agent2.lean" << 'EOF'
import Erdos64Wave9Agent2

#print axioms E64Wave9Agent2.abelian_normal_intersection_external_c4_or_c8
#print axioms E64Wave9Agent2.abelian_normal_intersection_c4_or_c8
#print axioms E64Wave9Agent2.normal_elem2_same_coset_c4
#print axioms E64Wave9Agent2.normal_elem2_lift_cycle
#print axioms E64Wave9Agent2.normal_elem2_eg_lift
#print axioms E64Wave9Agent2.abelian_bicayley_zero_c4_c8_c16
#print axioms E64Wave9Agent2.abelian_bicayley_c4_c8_c16
#print axioms E64Wave9Agent2.index2_abelian_cayley_c4_c8_c16
#print axioms E64Wave9Agent2.klein_by_z2_bipartite_c4_c8_c16
#print axioms E64Wave9Agent2.three_involutions_prod_sq_one_c4_c8_c16
#print axioms E64Wave9Agent2.metabelian_subcase4b_c4_c8_c16
#print axioms E64Wave9Agent2.metabelian_bipartite_main_c4_c8_c16
#print axioms E64Wave9Agent2.metabelian_three_involutions_c4_c8_c16
#print axioms E64Wave9Agent2.metabelian_three_involutions_eg
#print axioms E64Wave9Agent2.elem2_by_metabelian_three_involutions_eg
EOF

(
  cd "$LAKE_DIR"
  export LEAN_PATH="$LAKE_DIR:$(lake env printenv LEAN_PATH)"
  for m in "${MODULES[@]}"; do
    echo "=== Compiling ${m}.lean ==="
    lake env lean -DwarningAsError=true -o "$LAKE_DIR/${m}.olean" "$LAKE_DIR/${m}.lean"
  done
  echo "=== Running axiom audit ==="
  lake env lean "$LAKE_DIR/AuditWave9Agent2.lean" | tee "$OUT_DIR/axioms.txt"
)

python3 - "$JOB_DIR" "$OUT_DIR/axioms.txt" "$OUT_DIR/verification.json" "${MODULES[@]}" << 'PYEOF'
import hashlib, json, os, re, sys

job_dir, ax_path, out_path = sys.argv[1], sys.argv[2], sys.argv[3]
mods = sys.argv[4:]
shas = {f"{m}.lean": hashlib.sha256(open(os.path.join(job_dir, f"{m}.lean"), "rb").read()).hexdigest() for m in mods}
text = open(ax_path, "r", encoding="utf-8").read()

allowed = {"propext", "Classical.choice", "Quot.sound"}
axioms = {}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
    thm = m.group(1)
    ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
    bad = [a for a in ax_list if a not in allowed]
    if bad:
        raise SystemExit(f"ERROR: Disallowed axioms for {thm}: {bad}")
    axioms[thm] = sorted(ax_list)

if len(axioms) != 15:
    raise SystemExit(f"ERROR: Expected 15 audited theorems, got {len(axioms)}")

report = {
    "status": "PASS",
    "module": "Erdos64Wave9Agent2",
    "theorem_count": len(axioms),
    "axioms": axioms,
    "source_sha256": shas,
}
with open(out_path, "w", encoding="utf-8") as f:
    json.dump(report, f, indent=2)
print(json.dumps(report, indent=2))
PYEOF
