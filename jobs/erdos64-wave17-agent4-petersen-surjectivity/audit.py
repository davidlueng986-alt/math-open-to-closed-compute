#!/usr/bin/env python3
import argparse
import hashlib
import json
import re
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_THEOREMS = [
    "E64Wave17Agent4.even_dyadic_interval_contains_pow2",
    "E64Wave17Agent4.consecutive_port_delta_shift_two",
    "E64Wave17Agent4.consecutive_port_gcd_divides_two",
    "E64Wave17Agent4.odd_prime_trap_impossibility_consecutive_ports",
    "E64Wave17Agent4.cycle_pigeonhole_adjacent_ports",
    "E64Wave17Agent4.pigeonhole_triple_consecutive_ports_smashes_odd_primes",
    "E64Wave17Agent4.control_H3_zero_consecutive_ports_and_mod3_trap",
    "E64Wave17Agent4.consecutive_semigroup_bounded_interval",
    "E64Wave17Agent4.coprime_even_deltas_frobenius_dyadic_closure",
    "E64Wave17Agent4.consecutive_port_even_block_dyadic_closure",
    "E64Wave17Agent4.mobius_ladder_unconditional_pow2_closure",
    "E64Wave17Agent4.hamiltonian_consecutive_crossing_run_closure",
    "E64Wave17Agent4.two_component_majority_bridge_coupled_closure",
    "E64Wave17Agent4.bounded_multiplicity_frobenius_obstruction",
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
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out_text, re.DOTALL):
        thm = m.group(1)
        ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
        axioms[thm] = ax_list
    for m0 in re.finditer(r"'([^']+)' does not depend on any axioms", out_text):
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
        "module": "Wave17Agent4PetersenSurjectivity",
        "audited_count": len(EXPECTED_THEOREMS),
        "source_commit": args.source_commit.strip(),
        "lean_version": args.lean_version.strip(),
        "mathlib_commit": args.mathlib_commit.strip(),
        "axioms": {t: axioms[t] for t in EXPECTED_THEOREMS},
        "source_sha256": {"Wave17Agent4PetersenSurjectivity.lean": sha256},
    }
    with open(args.out_json, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(json.dumps(report, indent=2))

if __name__ == "__main__":
    main()
