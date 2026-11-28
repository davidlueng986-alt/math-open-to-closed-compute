#!/usr/bin/env python3
import json
import re
import subprocess
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

THEOREMS = [
    "E64Wave10Agent8.hasPow2_of_c4",
    "E64Wave10Agent8.hasPow2_of_c8",
    "E64Wave10Agent8.hasPow2_of_c16",
    "E64Wave10Agent8.comm_mem_derived",
    "E64Wave10Agent8.conj_mem_derived",
    "E64Wave10Agent8.cycle_of_word",
    "E64Wave10Agent8.metabelian_involution_in_derived_sq_eq_one",
    "E64Wave10Agent8.ThreeInvol.three_invol_no_c3_of_no_c4",
    "E64Wave10Agent8.ThreeInvol.three_invol_no_c5_of_no_c4_c8",
    "E64Wave10Agent8.ThreeInvol.three_invol_dihedral_len6_forces_c4_or_c8",
    "E64Wave10Agent8.ThreeInvol.three_invol_abc_sq_commutes",
    "E64Wave10Agent8.ThreeInvol.three_invol_two_len6_forces_c4_or_c8",
    "E64Wave10Agent8.ThreeInvol.three_invol_gen_dihedral_c4_c8_or_c16",
    "E64Wave10Agent8.ThreeInvol.three_invol_metabelian_w1_eq_one",
    "E64Wave10Agent8.ThreeInvol.three_invol_metabelian_no_c7_of_no_c4_c8",
    "E64Wave10Agent8.ThreeInvol.all_three_involution_metabelian_cayley_c4_c8_or_c16",
    "E64Wave10Agent8.ThreeInvol.all_three_involution_metabelian_cayley_erdos_gyarfas",
    "E64Wave10Agent8.type1_ab_abab_impossible",
    "E64Wave10Agent8.type1_len5_conjugacy_forces_comm",
    "E64Wave10Agent8.type1_len6_conjugacy_forces_a_pow8",
    "E64Wave10Agent8.type3_metabelian_w16_eq_one",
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
        "module": "Wave10Agent8MetabelianClosure",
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
