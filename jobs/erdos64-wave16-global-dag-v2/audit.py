#!/usr/bin/env python3
import hashlib
import json
import re
import sys
from pathlib import Path

EXPECTED = [
    "E64GlobalDAGv2.hasPower_of_subgraph",
    "E64GlobalDAGv2.connected_of_edgeCut_pos",
    "E64GlobalDAGv2.cubic_deleteEdge_near2",
    "E64GlobalDAGv2.deleteEdge_edgeCut_ge",
    "E64GlobalDAGv2.cubic_3ec_deleteEdge_twoEdgeConn",
    "E64GlobalDAGv2.legacy_brownComplete_forces_odd_cycle",
    "E64GlobalDAGv2.bipartite_no_legacy_brownComplete",
    "E64GlobalDAGv2.bipartite_3ec_cubic_refutes_legacy_H_MultiSlotExistence",
    "E64GlobalDAGv2.refute_legacy_H_MultiSlotExistence_fin6",
    "E64GlobalDAGv2.exists_pow2_in_dyadic_interval",
    "E64GlobalDAGv2.exists_pow2_in_even_dyadic_interval",
    "E64GlobalDAGv2.brown_complete_subset_sums",
    "E64GlobalDAGv2.even_brown_complete_subset_sums",
    "E64GlobalDAGv2.hasPower_of_evenBrownComplete_multiSlot",
    "E64GlobalDAGv2.hasPower_of_parityAware_multiSlot",
    "E64GlobalDAGv2.dual_parity_octave_sync",
    "E64GlobalDAGv2.quotient_cycle_matching_multislot_hasPower",
    "E64GlobalDAGv2.path_disjoint_chords_step2_hasPower",
    "E64GlobalDAGv2.cubic_unbounded_n_expander_or_clustered",
    "E64GlobalDAGv2.routeA_repaired_parityAware_master_closure",
    "E64GlobalDAGv2.routeA_from_quotient_matching_adjuster",
    "E64GlobalDAGv2.routeB_v2_unbounded_n_dichotomy_closure",
    "E64GlobalDAGv2.routeC_v2_2cut_leaves_closure",
    "E64GlobalDAGv2.global_dag_v2_master_disjunctive_closure",
    "E64GlobalDAGv2.control_system_evenBrown_separates_pow2_from_pow3",
    "E64GlobalDAGv2.control_system_3pow_fails_on_bipartite",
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
        "module": "Erdos64GlobalDAGv2",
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
