#!/usr/bin/env python3
import hashlib
import json
import re
import sys
from pathlib import Path

EXPECTED = [
    "E64GlobalDAGv3.hasPower_of_subgraph",
    "E64GlobalDAGv3.connected_of_edgeCut_pos",
    "E64GlobalDAGv3.cubic_deleteEdge_near2",
    "E64GlobalDAGv3.deleteEdge_edgeCut_ge",
    "E64GlobalDAGv3.cubic_3ec_deleteEdge_twoEdgeConn",
    "E64GlobalDAGv3.legacy_brownComplete_forces_odd_cycle",
    "E64GlobalDAGv3.bipartite_no_legacy_brownComplete",
    "E64GlobalDAGv3.bipartite_3ec_cubic_refutes_legacy_H_MultiSlotExistence",
    "E64GlobalDAGv3.refute_legacy_H_MultiSlotExistence_fin6",
    "E64GlobalDAGv3.ihara_bass_dyadic_gap_moore_obstruction",
    "E64GlobalDAGv3.giant_bridge_tree_impossibility_sharp",
    "E64GlobalDAGv3.exists_pow2_in_dyadic_interval",
    "E64GlobalDAGv3.exists_pow2_in_even_dyadic_interval",
    "E64GlobalDAGv3.brown_complete_subset_sums",
    "E64GlobalDAGv3.even_brown_complete_subset_sums",
    "E64GlobalDAGv3.hasPower_of_evenBrownComplete_multiSlot",
    "E64GlobalDAGv3.hasPower_of_parityAware_multiSlot",
    "E64GlobalDAGv3.dual_parity_octave_sync",
    "E64GlobalDAGv3.quotient_cycle_matching_multislot_hasPower",
    "E64GlobalDAGv3.path_disjoint_chords_step2_hasPower",
    "E64GlobalDAGv3.not_odd_prime_dvd_pow2",
    "E64GlobalDAGv3.odd_prime_congruence_trap_avoids_pow2",
    "E64GlobalDAGv3.coupled_residue_shift_hasPower",
    "E64GlobalDAGv3.coprime_coin_interval_cover",
    "E64GlobalDAGv3.coprime_even_steps_hasPower",
    "E64GlobalDAGv3.mod_odd_prime_trap_blocks_coprime_even_steps",
    "E64GlobalDAGv3.subcubic_deficit_parity_and_forest_obstruction",
    "E64GlobalDAGv3.crossrail_bipartite_breaks_one_third_forces_hasPower",
    "E64GlobalDAGv3.oddPrimeTrapFree_forces_hasPower",
    "E64GlobalDAGv3.cubic_unbounded_n_expander_or_clustered",
    "E64GlobalDAGv3.routeA_coupled_residue_collapses_to_oddPrimeTrapFree",
    "E64GlobalDAGv3.routeB_coprime_ears_collapses_to_oddPrimeTrapFree",
    "E64GlobalDAGv3.routeC_v3_crossrail_2cut_closure",
    "E64GlobalDAGv3.unified_odd_prime_congruence_trap_convergence",
    "E64GlobalDAGv3.global_dag_v3_master_disjunctive_closure",
    "E64GlobalDAGv3.control_system_evenBrown_separates_pow2_from_pow3",
    "E64GlobalDAGv3.control_system_3pow_fails_on_bipartite",
    "E64GlobalDAGv3.control_system_oddPrimeTrapFree_separates_pow2_from_pow3_and_modP",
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
        "module": "Erdos64GlobalDAGv3",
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
