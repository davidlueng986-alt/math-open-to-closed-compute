#!/usr/bin/env python3
import hashlib
import json
import re
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_THEOREMS = [
    "E64Wave15Agent1.petersen_2factor_complement_regular2",
    "E64Wave15Agent1.cycle_cross_edge_count_parity",
    "E64Wave15Agent1.chord_switch_two_cycles_sum_identity",
    "E64Wave15Agent1.crossing_chords_k4_seven_cycles",
    "E64Wave15Agent1.two_cycle_bridge_pair_four_spectrum",
    "E64Wave15Agent1.two_cycle_bridge_pair_parity_break",
    "E64Wave15Agent1.two_cycle_triple_bridge_twelve_spectrum",
    "E64Wave15Agent1.quotient_cycle_matching_multislot",
    "E64Wave15Agent1.quotient_cycle_brown_complete_hasPower",
    "E64Wave15Agent1.control_system_dyadic_vs_triadic_separation",
    "E64Wave15Agent1.antipodal_slot_collapse_obstruction",
    "E64Wave15Agent1.single_quotient_cycle_span_deficit_wall",
]

def main():
    lean_file, log_file, out_json, src_commit, lean_ver, mathlib_commit = sys.argv[1:7]
    src = open(lean_file, encoding="utf-8").read()
    log = open(log_file, encoding="utf-8").read()

    # 1. Strict banned-token check on source
    for tok in ["sorry", "admit", "native_decide", "axiom ", "unsafe "]:
        if re.search(r"\b" + tok.strip() + r"\b", src):
            raise SystemExit(f"AUDIT FAIL: banned token {tok!r} found in {lean_file}")

    # 2. Parse #print axioms output (may span multiple lines)
    axioms = {}
    pat = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.MULTILINE | re.DOTALL)
    for m in pat.finditer(log):
        name = m.group(1).strip()
        ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
        axioms[name] = ax_list

    missing = [t for t in EXPECTED_THEOREMS if t not in axioms]
    if missing:
        raise SystemExit(f"AUDIT FAIL: missing audited theorems in log: {missing}")

    for t in EXPECTED_THEOREMS:
        bad = [a for a in axioms[t] if a not in ALLOWED_AXIOMS]
        if bad:
            raise SystemExit(f"AUDIT FAIL: theorem {t} uses disallowed axioms: {bad}")

    sha = hashlib.sha256(src.encode("utf-8")).hexdigest()
    report = {
        "status": "PASS",
        "module": "Wave15Agent1Petersen2Factor",
        "audited_count": len(EXPECTED_THEOREMS),
        "source_commit": src_commit,
        "lean_version": lean_ver,
        "mathlib_commit": mathlib_commit,
        "axioms": {t: axioms[t] for t in EXPECTED_THEOREMS},
        "source_sha256": {"Wave15Agent1Petersen2Factor.lean": sha},
    }
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)

if __name__ == "__main__":
    main()
