#!/usr/bin/env bash
set -euo pipefail

mkdir -p out
SRC_DIR="$(pwd)/jobs/wave9_agent5"
git config --global --add safe.directory "$(pwd)" || true
GIT_SHA="${GITHUB_SHA:-$(git rev-parse HEAD)}"

# Auto-detect prebuilt Mathlib lake project directory inside container
LAKE_DIR=""
for cand in /opt/lean-project /opt/mathlib-workspace /opt/mathlib /workspace/mathlib /root/mathlib; do
  if [ -f "$cand/lakefile.toml" ] || [ -f "$cand/lakefile.lean" ]; then
    LAKE_DIR="$cand"
    break
  fi
done
if [ -z "$LAKE_DIR" ]; then
  LAKE_DIR="$(dirname "$(find /opt /workspace /root -maxdepth 3 \( -name lakefile.toml -o -name lakefile.lean \) 2>/dev/null | head -n 1)")"
fi
echo "Using LAKE_DIR=$LAKE_DIR"
LEAN_VER="$(lean --version)"
echo "$LEAN_VER"

MATHLIB_SHA="unknown"
if [ -f "$LAKE_DIR/lake-manifest.json" ]; then
  MATHLIB_SHA="$(python3 -c 'import json,sys; d=json.load(open(sys.argv[1])); print(next((p["rev"] for p in d.get("packages",[]) if p.get("name")=="mathlib"), "unknown"))' "$LAKE_DIR/lake-manifest.json")"
fi
echo "MATHLIB_SHA=$MATHLIB_SHA"

cp "$SRC_DIR/Erdos64Wave9Agent5.lean" "$LAKE_DIR/Erdos64Wave9Agent5.lean"

cat > "$LAKE_DIR/AuditWave9Agent5.lean" << 'EOF'
import Erdos64Wave9Agent5

#print axioms E64Wave9Agent5.cayleyGraph_hasSimpleCycle_of_word
#print axioms E64Wave9Agent5.biCayleyGraph_shift_cycle
#print axioms E64Wave9Agent5.biCayley_c4_of_two_u
#print axioms E64Wave9Agent5.biCayley_c4_of_two_v
#print axioms E64Wave9Agent5.biCayley_c4_of_two_vu
#print axioms E64Wave9Agent5.biCayley_c4_of_u_add_v
#print axioms E64Wave9Agent5.biCayley_c4_of_v_eq_two_u
#print axioms E64Wave9Agent5.biCayley_c4_of_u_eq_two_v
#print axioms E64Wave9Agent5.biCayley_c8_of_three_u
#print axioms E64Wave9Agent5.biCayley_c8_of_v_eq_three_u
#print axioms E64Wave9Agent5.biCayley_c8_of_v_eq_neg_two_u
#print axioms E64Wave9Agent5.biCayley_c8_of_u_eq_neg_two_v
#print axioms E64Wave9Agent5.biCayley_c16_generic
#print axioms E64Wave9Agent5.biCayley_abelian_has_4_8_16
#print axioms E64Wave9Agent5.biCayley_abelian_erdos_gyarfas
#print axioms E64Wave9Agent5.normal_two_subgroup_lift_pow2_cycle
#print axioms E64Wave9Agent5.normal_finite_two_group_lift_pow2_cycle
#print axioms E64Wave9Agent5.abelian_figure_eight_lift_pow2_cycle
#print axioms E64Wave9Agent5.metabelian_type1_wI_eq_one
#print axioms E64Wave9Agent5.non_metabelian_abc2_universal_16_walk
#print axioms E64Wave9Agent5.metabelian_deg4_w4_eq_one
#print axioms E64Wave9Agent5.metabelian_type2_wII_eq_one
#print axioms E64Wave9Agent5.metabelian_type1_girth7_has_pow2_cycle
EOF

pushd "$LAKE_DIR" > /dev/null
lake env lean -DwarningAsError=true -o Erdos64Wave9Agent5.olean Erdos64Wave9Agent5.lean
LEAN_PATH="$LAKE_DIR:$(lake env printenv LEAN_PATH)" lake env lean -DwarningAsError=true AuditWave9Agent5.lean > /tmp/axioms.txt
popd > /dev/null

cp /tmp/axioms.txt out/axioms.txt
cat out/axioms.txt

python3 - "$GIT_SHA" "$LEAN_VER" "$MATHLIB_SHA" "$SRC_DIR/Erdos64Wave9Agent5.lean" << 'PYEOF'
import hashlib, json, re, sys

git_sha, lean_ver, mathlib_sha, src_path = sys.argv[1:5]
with open("out/axioms.txt") as f:
    text = f.read()

axioms = {}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
    name = m.group(1)
    ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for a in ax_list:
        if a not in allowed:
            raise SystemExit(f"FORBIDDEN AXIOM {a} in {name}")
    axioms[name] = sorted(ax_list)

for m0 in re.finditer(r"'([^']+)' does not depend on any axioms", text):
    axioms[m0.group(1)] = []

expected = 23
if len(axioms) != expected:
    raise SystemExit(f"Expected {expected} audited declarations, got {len(axioms)}")

with open(src_path, "rb") as f:
    sha256 = hashlib.sha256(f.read()).hexdigest()

report = {
    "status": "PASS",
    "module": "Erdos64Wave9Agent5",
    "audited_theorems": len(axioms),
    "source_commit": git_sha,
    "lean_version": lean_ver,
    "mathlib_commit": mathlib_sha,
    "axioms": axioms,
    "source_sha256": {"Erdos64Wave9Agent5.lean": sha256},
}
with open("out/lean_audit.json", "w") as f:
    json.dump(report, f, indent=2)
print(json.dumps(report, indent=2))
PYEOF
