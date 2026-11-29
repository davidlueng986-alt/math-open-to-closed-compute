#!/usr/bin/env python3
import hashlib
import json
import re
import sys
from pathlib import Path

EXPECTED = [
    "E64Wave13Agent3.expander_clean_subexpander",
    "E64Wave13Agent3.clean_subexpander_exit_density",
    "E64Wave13Agent3.expander_dfs_long_simple_path",
    "E64Wave13Agent3.subexpander_short_path_between_sets",
    "E64Wave13Agent3.expander_cycle_in_window",
    "E64Wave13Agent3.expander_next_disjoint_cycle",
    "E64Wave13Agent3.cycle_pigeonhole_small_base_shift",
    "E64Wave13Agent3.strong_expander_cycle_all_shifts",
    "E64Wave13Agent3.parity_universal_brown_complete",
    "E64Wave13Agent3.macro_shift_exponential_bootstrap",
    "E64Wave13Agent3.hasPower_of_simpleCycleList",
    "E64Wave13Agent3.control_system_bipartite_3pow_impossible",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main():
    lean_path = Path(sys.argv[1])
    axioms_path = Path(sys.argv[2])
    commit = Path(sys.argv[3]).read_text().strip()
    lean_ver = Path(sys.argv[4]).read_text().strip()
    mathlib_commit = Path(sys.argv[5]).read_text().strip()

    src = lean_path.read_text()
    for bad in ("sorryAx", "native_decide", "admit", "axiom "):
        if bad in src:
            raise SystemExit(f"Forbidden token found in source: {bad}")

    txt = axioms_path.read_text()
    axioms_map = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", txt, re.DOTALL):
        thm = m.group(1)
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        axioms_map[thm] = sorted(axs)
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", txt):
        axioms_map[m.group(1)] = []

    missing = [t for t in EXPECTED if t not in axioms_map]
    if missing:
        raise SystemExit(f"Missing audited theorems: {missing}")

    for thm, axs in axioms_map.items():
        bad_ax = set(axs) - ALLOWED_AXIOMS
        if bad_ax:
            raise SystemExit(f"Non-standard axioms in {thm}: {bad_ax}")

    report = {
        "status": "PASS",
        "module": "Wave13Agent3AdjusterExtraction",
        "audited_count": len(EXPECTED),
        "source_commit": commit,
        "lean_version": lean_ver,
        "mathlib_commit": mathlib_commit,
        "axioms": {t: axioms_map[t] for t in EXPECTED},
        "source_sha256": {
            lean_path.name: hashlib.sha256(lean_path.read_bytes()).hexdigest()
        },
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
