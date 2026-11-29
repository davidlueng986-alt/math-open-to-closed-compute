#!/usr/bin/env python3
import hashlib
import json
import re
import sys
from pathlib import Path

EXPECTED = [
    "E64Wave15Agent2.hasPower_of_subgraph",
    "E64Wave15Agent2.brownComplete_forces_odd_cycle",
    "E64Wave15Agent2.bipartite_no_brownComplete_multiSlot",
    "E64Wave15Agent2.bipartite_3ec_cubic_refutes_H_MultiSlotExistence",
    "E64Wave15Agent2.refute_literal_H_MultiSlotExistence_fin6",
    "E64Wave15Agent2.even_brown_complete_subset_sums",
    "E64Wave15Agent2.hasPower_of_evenBrownComplete_multiSlot",
    "E64Wave15Agent2.hasPower_of_parityAware_multiSlot",
    "E64Wave15Agent2.routeA_repaired_parityAware_master_closure",
    "E64Wave15Agent2.near2_twice_edges_and_ear_count",
    "E64Wave15Agent2.ear_addition_betti_increment",
    "E64Wave15Agent2.theta_ear_triad_cycles",
    "E64Wave15Agent2.theta_ear_power2_shortcut",
    "E64Wave15Agent2.control_system_evenBrown_separates_pow2_from_pow3",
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
        "module": "Wave15Agent2EarMultiSlot",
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
