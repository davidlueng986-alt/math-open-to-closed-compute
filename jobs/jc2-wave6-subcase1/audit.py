import json
import re
import sys

lean_file = sys.argv[1]
out_file = sys.argv[2]

with open(lean_file, "r", encoding="utf-8") as f:
    src = f.read()

with open(out_file, "r", encoding="utf-8") as f:
    out = f.read()

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
errors = []

if re.search(r"\bsorry\b", src):
    errors.append("Found 'sorry' in Lean source")
if re.search(r"\badmit\b", src):
    errors.append("Found 'admit' in Lean source")
if re.search(r"\baxiom\b", src):
    errors.append("Found custom 'axiom' in Lean source")

axioms_map = {}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out, re.S):
    thm = m.group(1)
    axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
    axioms_map[thm] = axs
    for a in axs:
        if a not in ALLOWED:
            errors.append(f"Disallowed axiom {a} in {thm}")

if not axioms_map:
    errors.append("No '#print axioms' output found")

report = {
    "status": "PASS" if not errors else "FAIL",
    "file": lean_file,
    "axioms": axioms_map,
}
if errors:
    report["errors"] = errors

print(json.dumps(report, indent=2))
sys.exit(0 if not errors else 1)
