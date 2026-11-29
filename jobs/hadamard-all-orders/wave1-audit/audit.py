#!/usr/bin/env python3
import hashlib
import json
import re
import sys
from pathlib import Path

EXPECTED = [
    "HadamardWave1Audit.power65_cover_inside_D",
    "HadamardWave1Audit.power85_cover_inside_D",
    "HadamardWave1Audit.star1195_mod7_obstruction",
    "HadamardWave1Audit.generalized_universal_cert_basis",
    "HadamardWave1Audit.odd_sum_odd_count_is_odd",
    "HadamardWave1Audit.unbordered_gs_599_dead_end_13",
    "HadamardWave1Audit.unbordered_gs_599_dead_end_23",
    "HadamardWave1Audit.bordered_gs_divisibility_599",
    "HadamardWave1Audit.brc_hadamard_trivial_and_2396_four_squares",
    "HadamardWave1Audit.pivot_pm1_parity_obstruction",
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
        "module": "HadamardWave1Audit",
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
