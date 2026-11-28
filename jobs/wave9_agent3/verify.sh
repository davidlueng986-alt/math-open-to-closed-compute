#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT_DIR="${1:-$SCRIPT_DIR/out}"
mkdir -p "$OUT_DIR"

WORK_DIR="$(mktemp -d)"
trap 'rm -rf "$WORK_DIR"' EXIT

cp "$SCRIPT_DIR/Wave9Agent3Core.lean" "$WORK_DIR/"
cp "$SCRIPT_DIR/Wave9Agent3Metabelian.lean" "$WORK_DIR/"
cp "$SCRIPT_DIR/Wave9Agent3Covers.lean" "$WORK_DIR/"

cat > "$WORK_DIR/Wave9Agent3Audit.lean" << 'EOF'
import Wave9Agent3Core
import Wave9Agent3Metabelian
import Wave9Agent3Covers

#print axioms E64Wave9Agent3.simple_cycle_of_word_of_girth
#print axioms E64Wave9Agent3.metabelian_cayley_two_noninvol_hasPower
#print axioms E64Wave9Agent3.metabelian_cayley_three_invol_hasPower
#print axioms E64Wave9Agent3.metabelian_cayley_case2_invol_comm_hasPower
#print axioms E64Wave9Agent3.metabelian_cayley_case2_invol_is_comm_hasPower
#print axioms E64Wave9Agent3.metabelian_cayley_case2_ab_comm_girth9_hasPower
#print axioms E64Wave9Agent3.metabelian_cayley_case2_girth17_hasPower
#print axioms E64Wave9Agent3.metabelian_cayley_case3_or_case1_hasPower
#print axioms E64Wave9Agent3.group_cover_zero_voltage_cycle_lifts
#print axioms E64Wave9Agent3.group_cover_involution_cycle_doubles
#print axioms E64Wave9Agent3.dihedral_cover_odd_c8_hasPower
#print axioms E64Wave9Agent3.dihedral_cover_same_coset_theta_commutator
#print axioms E64Wave9Agent3.abelian_cover_figure_eight_dichotomy
#print axioms E64Wave9Agent3.abelian_cover_figure_eight_pow2
EOF

echo "=== Lean 4.36.0 Verification (-DwarningAsError=true) ==="
cd /opt/mathlib4
lean --version

echo "[1/4] Compiling Wave9Agent3Core.lean ..."
lake env lean --root="$WORK_DIR" -DwarningAsError=true \
  -o "$WORK_DIR/Wave9Agent3Core.olean" "$WORK_DIR/Wave9Agent3Core.lean"

echo "[2/4] Compiling Wave9Agent3Covers.lean ..."
LEAN_PATH="$WORK_DIR:$(lake env printenv LEAN_PATH)" \
  lake env lean --root="$WORK_DIR" -DwarningAsError=true \
  -o "$WORK_DIR/Wave9Agent3Covers.olean" "$WORK_DIR/Wave9Agent3Covers.lean"

echo "[3/4] Compiling Wave9Agent3Metabelian.lean ..."
LEAN_PATH="$WORK_DIR:$(lake env printenv LEAN_PATH)" \
  lake env lean --root="$WORK_DIR" -DwarningAsError=true \
  -o "$WORK_DIR/Wave9Agent3Metabelian.olean" "$WORK_DIR/Wave9Agent3Metabelian.lean"

echo "[4/4] Running Axiom Audit (14 theorems) ..."
LEAN_PATH="$WORK_DIR:$(lake env printenv LEAN_PATH)" \
  lake env lean --root="$WORK_DIR" -DwarningAsError=true \
  "$WORK_DIR/Wave9Agent3Audit.lean" | tee "$OUT_DIR/axioms_raw.txt"

echo "=== Checking Axiom Purity & Forbidden Tokens (code only) ==="
if grep -E "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler" "$OUT_DIR/axioms_raw.txt"; then
  echo "FAIL: Forbidden axiom detected!"
  exit 1
fi

python3 - "$SCRIPT_DIR/Wave9Agent3Core.lean" \
          "$SCRIPT_DIR/Wave9Agent3Metabelian.lean" \
          "$SCRIPT_DIR/Wave9Agent3Covers.lean" << 'PYEOF'
import re, sys
for path in sys.argv[1:]:
    s = open(path).read()
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    s = re.sub(r"--[^\n]*", "", s)
    m = re.search(r"\b(sorry|admit|native_decide|axiom)\b", s)
    assert m is None, f"Forbidden token '{m.group(0)}' in {path}"
print("PASS: Zero forbidden tokens in Lean code.")
PYEOF

python3 - "$OUT_DIR/axioms_raw.txt" "$OUT_DIR/lean_axiom_audit.json" << 'PYEOF'
import json, re, sys
raw = open(sys.argv[1]).read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
theorems = []
for line in raw.splitlines():
    m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", line.strip())
    if m:
        name = m.group(1)
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        bad = [a for a in axs if a not in allowed]
        assert not bad, f"Disallowed axioms on {name}: {bad}"
        theorems.append({"theorem": name, "axioms": axs, "status": "LEAN_VERIFIED"})
    else:
        m0 = re.match(r"^'([^']+)' does not depend on any axioms", line.strip())
        if m0:
            theorems.append({"theorem": m0.group(1), "axioms": [], "status": "LEAN_VERIFIED"})

assert len(theorems) == 14, f"Expected 14 theorems, got {len(theorems)}"
out = {
    "lean_version": "4.36.0",
    "warning_as_error": True,
    "theorem_count": len(theorems),
    "sorry_ax_count": 0,
    "native_decide_count": 0,
    "theorems": theorems,
}
open(sys.argv[2], "w").write(json.dumps(out, indent=2) + "\n")
print(f"PASS: All {len(theorems)} theorems verified with standard axioms only!")
PYEOF

sha256sum "$SCRIPT_DIR/Wave9Agent3Core.lean" \
          "$SCRIPT_DIR/Wave9Agent3Metabelian.lean" \
          "$SCRIPT_DIR/Wave9Agent3Covers.lean" | tee "$OUT_DIR/lean_sha256.txt"
