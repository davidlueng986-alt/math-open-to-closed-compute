#!/usr/bin/env python3
"""Strict Lean 4 axiom & sorry auditor for CollatzDisproofObstructions.lean."""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

lean_src = open("CollatzDisproofObstructions.lean", encoding="utf-8").read()
# Strip comments before checking for sorry / axiom
no_block = re.sub(r"/-.*?-/", "", lean_src, flags=re.S)
no_line = re.sub(r"--.*", "", no_block)
assert "sorry" not in no_line, "Forbidden `sorry` found in Lean source!"
assert not re.search(r"\baxiom\b", no_line), "Forbidden custom `axiom` found in Lean source!"

log = open("lean_check.log", encoding="utf-8").read()
print(log)
assert "sorryAx" not in log, "sorryAx appeared in #print axioms output!"

axiom_lines = [l.strip() for l in log.splitlines() if "depends on axioms:" in l or "does not depend on any axioms" in l]
assert len(axiom_lines) == 9, f"Expected 9 #print axioms lines, got {len(axiom_lines)}"
for line in axiom_lines:
    if "depends on axioms:" in line:
        rhs = line.split("depends on axioms:")[1].strip().strip("[]")
        used = {a.strip() for a in rhs.split(",") if a.strip()}
        bad = used - ALLOWED
        assert not bad, f"Disallowed axioms used: {bad} in line: {line}"

print("LEAN_AUDIT_PASSED: 9 theorems verified, zero sorry, standard axioms only.")
