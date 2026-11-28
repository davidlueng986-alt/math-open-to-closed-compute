#!/usr/bin/env python3
import json
import re
import subprocess
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

THEOREMS = [
    "E64Wave10Agent4.hasPow2Cycle_of_c4",
    "E64Wave10Agent4.hasPow2Cycle_of_c8",
    "E64Wave10Agent4.hasPow2Cycle_of_c16",
    "E64Wave10Agent4.hasPow2Cycle_of_c32",
    "E64Wave10Agent4.normal_abelian_intersect_c4_or_c8",
    "E64Wave10Agent4.normal_abelian_same_coset_nonsquare_c4_or_c8",
    "E64Wave10Agent4.normal_abelian_typeI_general_c16",
    "E64Wave10Agent4.normal_abelian_typeI_sq_c8",
    "E64Wave10Agent4.normal_abelian_typeI_comm_sq_identity",
    "E64Wave10Agent4.normal_abelian_typeI_inv_order3_c8",
    "E64Wave10Agent4.normal_abelian_typeI_inv_m2_c4_or_c8",
    "E64Wave10Agent4.normal_abelian_typeI_inv_w16",
    "E64Wave10Agent4.normal_abelian_typeII_general_c16",
    "E64Wave10Agent4.normal_abelian_typeII_comm_order3_c8",
    "E64Wave10Agent4.normal_abelian_typeII_comm_w16",
    "E64Wave10Agent4Barbell.semidirect_abelian_barbell_lift_case_comm_or_inv",
    "E64Wave10Agent4Barbell.semidirect_abelian_barbell_lift_case_general",
    "E64Wave10Agent4Barbell.semidirect_abelian_barbell_lift_master",
    "E64Wave10Agent4Barbell.noncayley_abelian_voltage_barbell_lift",
    "E64Wave10Agent4Barbell.metabelian_typeI_ord_ge7_erdos_gyarfas",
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
        "modules": ["Wave10Agent4NormalAbelian", "Wave10Agent4Barbell"],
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
