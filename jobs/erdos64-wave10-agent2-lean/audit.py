#!/usr/bin/env python3
import json
import re
import subprocess
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

THEOREMS = [
    "E64Wave10Agent2.hasPow2Cycle_of_c4",
    "E64Wave10Agent2.hasPow2Cycle_of_c8",
    "E64Wave10Agent2.hasPow2Cycle_of_c16",
    "E64Wave10Agent2.hasPow2Cycle_of_c32",
    "E64Wave10Agent2.inv3_cayley_c4_of_word4",
    "E64Wave10Agent2.inv3_c4_of_abab",
    "E64Wave10Agent2.inv3_c4_of_abac",
    "E64Wave10Agent2.inv3_c4_of_abcb",
    "E64Wave10Agent2.inv3_c4_of_abc_eq_one",
    "E64Wave10Agent2.inv3_cayley_c4_or_c8_of_word8",
    "E64Wave10Agent2.inv3_cayley_c4_or_c8_of_order4",
    "E64Wave10Agent2.metabelian_w16_eq_one",
    "E64Wave10Agent2.inv3_c4_or_c8_of_ababac",
    "E64Wave10Agent2.inv3_c4_c8_or_c16_of_abcabc",
    "E64Wave10Agent2.inv3_c4_or_c8_of_abcabcb",
    "E64Wave10Agent2.inv3_triple_commute_forces_c4_or_c8",
    "E64Wave10Agent2.metabelian_w16_cycle_or_commute",
    "E64Wave10Agent2.metabelian_3inv_has_c4_c8_or_c16",
    "E64Wave10Agent2.metabelian_3inv_erdos_gyarfas",
    "E64Wave10Agent2.metabelian_1inv_base_invert",
    "E64Wave10Agent2.metabelian_1inv_conj_invert",
    "E64Wave10Agent2.metabelian_1inv_involution_law",
    "E64Wave10Agent2.metabelian_1inv_w14_eq_one",
    "E64Wave10Agent2.metabelian_1inv_w32_eq_one",
]

def main():
    log_path = Path(sys.argv[1])
    out_path = Path(sys.argv[2])
    text = log_path.read_text()

    axioms_map = {}
    pat_dep = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.MULTILINE | re.DOTALL)
    for m in pat_dep.finditer(text):
        name = m.group(1).strip()
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        axioms_map[name] = sorted(axs)
    pat_none = re.compile(r"'([^']+)' does not depend on any axioms", re.MULTILINE)
    for m in pat_none.finditer(text):
        name = m.group(1).strip()
        axioms_map[name] = []

    missing = [t for t in THEOREMS if t not in axioms_map]
    bad = {}
    for t in THEOREMS:
        if t in axioms_map:
            extra = [a for a in axioms_map[t] if a not in ALLOWED_AXIOMS]
            if extra:
                bad[t] = extra

    lean_ver = subprocess.check_output(["lean", "--version"], text=True).strip()
    report = {
        "status": "PASS" if (not missing and not bad) else "FAIL",
        "module": "Wave10Agent2Metabelian",
        "audited_count": len(THEOREMS),
        "lean_version": lean_ver,
        "missing_theorems": missing,
        "disallowed_axioms": bad,
        "axioms": {t: axioms_map.get(t, []) for t in THEOREMS},
    }
    out_path.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    if missing or bad:
        sys.exit(1)

if __name__ == "__main__":
    main()
