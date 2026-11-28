#!/usr/bin/env python3
import json
import re
import subprocess
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

THEOREMS = [
    "E64Wave9Agent8.hasPow2Cycle_of_c4",
    "E64Wave9Agent8.hasPow2Cycle_of_c8",
    "E64Wave9Agent8.hasPow2Cycle_of_c16",
    "E64Wave9Agent8.dyadic_interval_contains_pow2",
    "E64Wave9Agent8.commuting_pair_has_c4",
    "E64Wave9Agent8.abelian_cayley_has_c4",
    "E64Wave9Agent8.normal_abelian_commutator_c4_or_c8",
    "E64Wave9Agent8.normal_abelian_intersect_erdos_gyarfas",
    "E64Wave9Agent8.index2_subcase3a_three_involutions",
    "E64Wave9Agent8.index2_subcase3bi_two_noninvolutions",
    "E64Wave9Agent8.index2_subcase3bii_noninvolution_and_involution",
    "E64Wave9Agent8.index2_subgroup_normal",
    "E64Wave9Agent8.index2_abelian_cayley_c4_c8_or_c16",
    "E64Wave9Agent8.index2_abelian_cayley_erdos_gyarfas",
    "E64Wave9Agent8.dihedral_cayley_erdos_gyarfas",
    "E64Wave9Agent8.generalized_dihedral_cayley_erdos_gyarfas",
    "E64Wave9Agent8.bicayley_abelian_has_c4_c8_or_c16",
    "E64Wave9Agent8.sharpness_z23_no_c4_relations",
    "E64Wave9Agent8.sharpness_z23_no_c8_relations",
    "E64Wave9Agent8.sharpness_z23_has_c16",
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
        "module": "Wave9Agent8Index2AbelianCayley",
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
