#!/usr/bin/env python3
import argparse
import hashlib
import json
import re
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_THEOREMS = [
    "E64Wave16Agent2.even_dyadic_interval_contains_pow2",
    "E64Wave16Agent2.even_dyadic_misses_all_pow3",
    "E64Wave16Agent2.triple_attachment_antipodal_bypass",
    "E64Wave16Agent2.coupled_block_chain_even_dyadic_pow2",
    "E64Wave16Agent2.coarse_stride_misses_pow2_obstruction",
    "E64Wave16Agent2.coupled_residue_shift_even_dyadic_pow2",
    "E64Wave16Agent2.even_subset_sum_brown_complete",
    "E64Wave16Agent2.coupled_brown_quotient_cycles_pow2",
    "E64Wave16Agent2.chord_cycles_sum_and_parity",
    "E64Wave16Agent2.crossing_k4_all_even_of_odd_chords",
    "E64Wave16Agent2.bipartite_hamiltonian_all_chords_odd_span",
    "E64Wave16Agent2.hamiltonian_bounded_odd_chord_gap_closure",
    "E64Wave16Agent2.crossing_fan_star_dyadic_closure",
    "E64Wave16Agent2.residue_congruence_lift_obstruction",
]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean-file", required=True)
    ap.add_argument("--lean-output", required=True)
    ap.add_argument("--source-commit", required=True)
    ap.add_argument("--lean-version", required=True)
    ap.add_argument("--mathlib-commit", required=True)
    ap.add_argument("--out-json", required=True)
    args = ap.parse_args()

    with open(args.lean_file, "rb") as f:
        lean_bytes = f.read()
    sha256 = hashlib.sha256(lean_bytes).hexdigest()
    lean_text = lean_bytes.decode("utf-8")

    if re.search(r"\bsorry\b", lean_text):
        print("FAIL: 'sorry' found in Lean source", file=sys.stderr)
        sys.exit(1)
    if re.search(r"\bnative_decide\b", lean_text):
        print("FAIL: 'native_decide' found in Lean source", file=sys.stderr)
        sys.exit(1)

    with open(args.lean_output, "r", encoding="utf-8") as f:
        out_text = f.read()

    axioms = {}
    for line in out_text.splitlines():
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
        if m:
            thm = m.group(1)
            ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
            axioms[thm] = ax_list
        m0 = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
        if m0:
            axioms[m0.group(1)] = []

    missing = [t for t in EXPECTED_THEOREMS if t not in axioms]
    if missing:
        print(f"FAIL: Missing audited theorems: {missing}", file=sys.stderr)
        sys.exit(1)

    for thm, ax_list in axioms.items():
        bad = [a for a in ax_list if a not in ALLOWED_AXIOMS]
        if bad:
            print(f"FAIL: Disallowed axioms in {thm}: {bad}", file=sys.stderr)
            sys.exit(1)

    report = {
        "status": "PASS",
        "module": "Wave16Agent2PetersenCoupled",
        "audited_count": len(EXPECTED_THEOREMS),
        "source_commit": args.source_commit.strip(),
        "lean_version": args.lean_version.strip(),
        "mathlib_commit": args.mathlib_commit.strip(),
        "axioms": {t: axioms[t] for t in EXPECTED_THEOREMS},
        "source_sha256": {"Wave16Agent2PetersenCoupled.lean": sha256},
    }
    with open(args.out_json, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(json.dumps(report, indent=2))

if __name__ == "__main__":
    main()
