#!/usr/bin/env python3
"""Strict zero-sorry, standard-axioms-only audit for Wave16Agent4ExpanderStep2.lean."""

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_PATTERNS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bunsafe\b",
    r"\bimplemented_by\b",
    r"\bextern\b",
    r"\bsorryAx\b",
]

EXPECTED_THEOREMS = [
    "E64Wave16Agent4.expander_iterBall_growth",
    "E64Wave16Agent4.expander_robust_short_path_avoiding",
    "E64Wave16Agent4.expander_disjoint_short_paths_packing",
    "E64Wave16Agent4.path_crossing_external_ear",
    "E64Wave16Agent4.even_dyadic_interval_hasPower",
    "E64Wave16Agent4.coprime_coin_interval_cover",
    "E64Wave16Agent4.coprime_even_steps_hasPower",
    "E64Wave16Agent4.brown_complete_subset_sums",
    "E64Wave16Agent4.brown_even_steps_hasPower",
    "E64Wave16Agent4.disjoint_ear_adjusters_subset_sum_cycles",
    "E64Wave16Agent4.disjoint_ear_adjusters_coprime_hasPower",
    "E64Wave16Agent4.disjoint_ear_adjusters_brown_hasPower",
    "E64Wave16Agent4.mod3_cycle_trap_no_power_and_no_coprime_even",
]


def strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    return src


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean-file", required=True)
    ap.add_argument("--log-file", required=True)
    ap.add_argument("--commit", required=True)
    ap.add_argument("--lean-version", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    lean_path = Path(args.lean_file)
    src = lean_path.read_text(encoding="utf-8")
    code = strip_comments(src)

    for pat in FORBIDDEN_PATTERNS:
        if re.search(pat, code):
            print(f"FAIL: forbidden pattern {pat} found in {lean_path}", file=sys.stderr)
            sys.exit(1)

    log = Path(args.log_file).read_text(encoding="utf-8")
    axioms_map = {}
    for line in log.splitlines():
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", line.strip())
        if m:
            thm = m.group(1)
            axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
            axioms_map[thm] = sorted(axs)
            bad = set(axs) - ALLOWED_AXIOMS
            if bad:
                print(f"FAIL: {thm} uses disallowed axioms: {bad}", file=sys.stderr)
                sys.exit(1)
        m2 = re.match(r"^'([^']+)' does not depend on any axioms", line.strip())
        if m2:
            axioms_map[m2.group(1)] = []

    missing = [t for t in EXPECTED_THEOREMS if t not in axioms_map]
    if missing:
        print(f"FAIL: missing audited theorems: {missing}", file=sys.stderr)
        sys.exit(1)

    report = {
        "status": "PASS",
        "module": "Wave16Agent4ExpanderStep2",
        "audited_count": len(axioms_map),
        "source_commit": args.commit,
        "lean_version": args.lean_version,
        "axioms": axioms_map,
        "source_sha256": {
            lean_path.name: hashlib.sha256(lean_path.read_bytes()).hexdigest()
        },
    }
    Path(args.out).write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
