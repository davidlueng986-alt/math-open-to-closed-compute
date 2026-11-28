#!/usr/bin/env bash
set -euo pipefail

mkdir -p out
SRC_DIR="$(pwd)/jobs/wave10_agent5"
git config --global --add safe.directory "$(pwd)" || true
GIT_SHA="${GITHUB_SHA:-$(git rev-parse HEAD || echo unknown)}"

LAKE_DIR=""
for cand in /opt/mathlib4 /opt/lean-project /opt/mathlib-workspace /opt/mathlib /workspace/mathlib /root/mathlib; do
  if [ -f "$cand/lakefile.toml" ] || [ -f "$cand/lakefile.lean" ]; then
    LAKE_DIR="$cand"
    break
  fi
done
if [ -z "$LAKE_DIR" ]; then
  LAKE_DIR="$(dirname "$(find /opt /workspace /root -maxdepth 2 \( -name lakefile.toml -o -name lakefile.lean \) 2>/dev/null | head -n 1)")"
fi
echo "Using LAKE_DIR=$LAKE_DIR"
LEAN_VER="$(lean --version)"
echo "$LEAN_VER"

MATHLIB_SHA="unknown"
if [ -f "$LAKE_DIR/lake-manifest.json" ]; then
  MATHLIB_SHA="$(python3 -c 'import json,sys; d=json.load(open(sys.argv[1])); print(next((p["rev"] for p in d.get("packages",[]) if p.get("name")=="mathlib"), "unknown"))' "$LAKE_DIR/lake-manifest.json")"
elif [ -d "$LAKE_DIR/.git" ]; then
  git config --global --add safe.directory "$LAKE_DIR" || true
  MATHLIB_SHA="$(git -C "$LAKE_DIR" rev-parse HEAD 2>/dev/null || echo unknown)"
fi
echo "MATHLIB_SHA=$MATHLIB_SHA"

for mod in Wave10Agent5Part1 Wave10Agent5Part2 Wave10Agent5Part3 Wave10Agent5Part4 Erdos64Wave10Agent5; do
  cp "$SRC_DIR/${mod}.lean" "$LAKE_DIR/${mod}.lean"
done

cat > "$LAKE_DIR/AuditWave10Agent5.lean" << 'EOF'
import Erdos64Wave10Agent5

#print axioms E64Wave10Agent5.tailless_nb_gt_nonsimple_implies_simple_cycle
#print axioms E64Wave10Agent5.tailless_nb_gt_nonsimple_implies_pow2
#print axioms E64Wave10Agent5.lucasPoly_add_eq_nbPoly_sub_sum
#print axioms E64Wave10Agent5.adjMatrix_isHermitian
#print axioms E64Wave10Agent5.nbCount_two
#print axioms E64Wave10Agent5.nbCount_succ_succ
#print axioms E64Wave10Agent5.nbMatrix_eq_aeval_nbPoly
#print axioms E64Wave10Agent5.d_regular_one_step_tail_strip
#print axioms E64Wave10Agent5.d_regular_tailless_trace_eq_lucas_poly
#print axioms E64Wave10Agent5.hermitian_aeval_diag_eq_sum
#print axioms E64Wave10Agent5.hermitian_aeval_trace_eq_sum
#print axioms E64Wave10Agent5.connected_d_regular_extreme_eigenvector_edge
#print axioms E64Wave10Agent5.connected_d_regular_extreme_eigenvalue_info
#print axioms E64Wave10Agent5.lucasPoly_complex_root_bound
#print axioms E64Wave10Agent5.nbPoly_complex_root_bound
#print axioms E64Wave10Agent5.lucasPoly_eval_d
#print axioms E64Wave10Agent5.nbPoly_eval_d
#print axioms E64Wave10Agent5.spectral_expander_tailless_lower_bound
#print axioms E64Wave10Agent5.spectral_expander_vertex_nb_bound
#print axioms E64Wave10Agent5.spectral_expander_hasSimpleCycle_of_ineq
#print axioms E64Wave10Agent5.exists_pow2_in_dyadic_interval
#print axioms E64Wave10Agent5.spectral_expander_loglog_girth_erdos_gyarfas
#print axioms E64Wave10Agent5.ramanujan_log_girth_erdos_gyarfas
EOF

pushd "$LAKE_DIR" > /dev/null
BASE_PATH="$(lake env printenv LEAN_PATH)"
for mod in Wave10Agent5Part1 Wave10Agent5Part2 Wave10Agent5Part3 Wave10Agent5Part4 Erdos64Wave10Agent5; do
  echo "=== Building ${mod}.lean ==="
  LEAN_PATH="$LAKE_DIR:$BASE_PATH" lake env lean -DwarningAsError=true -o "${mod}.olean" "${mod}.lean"
  echo "=== PASS ${mod}.lean ==="
done
LEAN_PATH="$LAKE_DIR:$BASE_PATH" lake env lean -DwarningAsError=true AuditWave10Agent5.lean > /tmp/axioms.txt
popd > /dev/null

cp /tmp/axioms.txt out/axioms.txt
cat out/axioms.txt

python3 - "$GIT_SHA" "$LEAN_VER" "$MATHLIB_SHA" "$SRC_DIR" << 'PYEOF'
import hashlib, json, os, re, sys

git_sha, lean_ver, mathlib_sha, src_dir = sys.argv[1:5]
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

hashes = {}
for fn in ["Wave10Agent5Part1.lean", "Wave10Agent5Part2.lean", "Wave10Agent5Part3.lean", "Wave10Agent5Part4.lean", "Erdos64Wave10Agent5.lean"]:
    with open(os.path.join(src_dir, fn), "rb") as f:
        hashes[fn] = hashlib.sha256(f.read()).hexdigest()

report = {
    "status": "PASS",
    "module": "Erdos64Wave10Agent5",
    "audited_theorems": len(axioms),
    "source_commit": git_sha,
    "lean_version": lean_ver,
    "mathlib_commit": mathlib_sha,
    "axioms": axioms,
    "source_sha256": hashes,
}
with open("out/lean_audit.json", "w") as f:
    json.dump(report, f, indent=2)
print(json.dumps(report, indent=2))
PYEOF
