#!/usr/bin/env python3
import argparse
import hashlib
import json
import re
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_THEOREMS = [
    "E64Wave14Agent3.cubic_path_internal_third_edge_partition",
    "E64Wave14Agent3.cubic_path_cut_le_card_add_two",
    "E64Wave14Agent3.path_disjoint_chords_subset_sum_cycles",
    "E64Wave14Agent3.even_dyadic_interval_hasPower",
    "E64Wave14Agent3.path_disjoint_chords_step2_hasPower",
    "E64Wave14Agent3.path_nested_rainbow_distinct_cycles",
    "E64Wave14Agent3.path_mobius_ladder_distinct_cycles",
    "E64Wave14Agent3.chord_matching_trichotomy",
    "E64Wave14Agent3.cubic_expander_chordless_cycle_arc_growth",
    "E64Wave14Agent3.cubic_expander_chordless_cycle_ear_bound",
]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean-file", required=True)
    ap.add_argument("--lean-output", required=True)
    ap.add_argument("--source-commit", required=True)
    ap.add_argument("--lean-version", required=True)
    ap.add_argument("--out-json", required=True)
    args = ap.parse_args()

    src = open(args.lean_file, "r", encoding="utf-8").read()
    out = open(args.lean_output, "r", encoding="utf-8").read()

    if re.search(r"\b(sorry|admit|axiom|native_decide)\b", src):
        print("FAIL: forbidden token found in Lean source", file=sys.stderr)
        sys.exit(1)

    axioms_map = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out):
        thm = m.group(1)
        axs = sorted([a.strip() for a in m.group(2).split(",") if a.strip()])
        axioms_map[thm] = axs
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", out):
        axioms_map[m.group(1)] = []

    missing = [t for t in EXPECTED_THEOREMS if t not in axioms_map]
    bad = {t: axs for t, axs in axioms_map.items() if any(a not in ALLOWED_AXIOMS for a in axs)}

    if missing or bad:
        print(f"FAIL: missing={missing}, bad={bad}", file=sys.stderr)
        sys.exit(1)

    sha = hashlib.sha256(src.encode("utf-8")).hexdigest()
    report = {
        "status": "PASS",
        "module": "Wave14Agent3DFSChords",
        "audited_count": len(EXPECTED_THEOREMS),
        "source_commit": args.source_commit,
        "lean_version": args.lean_version,
        "axioms": {t: axioms_map[t] for t in EXPECTED_THEOREMS},
        "source_sha256": {"Wave14Agent3DFSChords.lean": sha},
    }
    with open(args.out_json, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(json.dumps(report, indent=2))

if __name__ == "__main__":
    main()
