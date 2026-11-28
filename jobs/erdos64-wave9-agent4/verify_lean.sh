#!/usr/bin/env bash
set -euo pipefail

mkdir -p out
SRC="$(pwd)/jobs/erdos64-wave9-agent4/Wave9Agent4FactorCycles.lean"
MATHLIB_DIR="/opt/mathlib4"

echo "Lean version:"
lean --version
echo "Using Mathlib workspace: $MATHLIB_DIR"

# Create a temporary audit file that imports our module and prints axioms for all 22 theorems
TMP_DIR="$(mktemp -d)"
cp "$SRC" "$TMP_DIR/Wave9Agent4FactorCycles.lean"

cat << 'EOF' >> "$TMP_DIR/Wave9Agent4FactorCycles.lean"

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

# First compile the pure source file with -DwarningAsError=true (zero warnings!)
(cd "$MATHLIB_DIR" && lake env lean -DwarningAsError=true "$SRC")

# Now run the axiom audit file and capture output
(cd "$MATHLIB_DIR" && lake env lean "$TMP_DIR/Wave9Agent4FactorCycles.lean") | tee out/axioms.log

# Parse and strictly validate axioms
python3 - "$SRC" out/axioms.log out/lean_audit.json << 'PYEOF'
import hashlib, json, re, sys

src_path, log_path, out_path = sys.argv[1], sys.argv[2], sys.argv[3]
sha256 = hashlib.sha256(open(src_path, "rb").read()).hexdigest()
text = open(log_path).read()

allowed = {"propext", "Classical.choice", "Quot.sound"}
axioms = {}
disallowed = {}

for line in text.splitlines():
    m = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", line.strip())
    if m:
        name = m.group(1)
        ax = [a.strip() for a in m.group(2).split(",") if a.strip()]
        axioms[name] = ax
        bad = [a for a in ax if a not in allowed]
        if bad:
            disallowed[name] = bad
    m0 = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
    if m0:
        axioms[m0.group(1)] = []

expected = 22
status = "PASS" if (len(axioms) == expected and not disallowed) else "FAIL"
report = {
    "status": status,
    "module": "Wave9Agent4FactorCycles",
    "audited_count": len(axioms),
    "expected_count": expected,
    "disallowed_axioms": disallowed,
    "source_sha256": sha256,
    "axioms": axioms,
}
with open(out_path, "w") as f:
    json.dump(report, f, indent=2)
print(json.dumps(report, indent=2))
if status != "PASS":
    sys.exit(1)
PYEOF
