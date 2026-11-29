#!/usr/bin/env python3
import hashlib
import json
import re
import sys
from pathlib import Path

EXPECTED_THEOREMS = [
    "E64Wave12Agent3.expander_ball1_growth",
    "E64Wave12Agent3.expander_ball_growth_iter",
    "E64Wave12Agent3.expander_ball_exceeds_half",
    "E64Wave12Agent3.expander_short_path_between_sets",
    "E64Wave12Agent3.expander_diameter_le",
    "E64Wave12Agent3.expander_robust_ball1_growth",
    "E64Wave12Agent3.expander_robust_ball_growth_iter",
    "E64Wave12Agent3.expander_robust_short_path_avoiding",
    "E64Wave12Agent3.exists_pow2_in_interval",
    "E64Wave12Agent3.exists_pow2_in_even_interval",
    "E64Wave12Agent3.brown_subset_sum_complete",
    "E64Wave12Agent3.brown_even_subset_sum_complete",
    "E64Wave12Agent3.hasPower_of_complete_adjuster_necklace",
    "E64Wave12Agent3.hasPower_of_even_adjuster_necklace",
    "E64Wave12Agent3.hasPower_of_dyadic_adjuster_necklace",
    "E64Wave12Agent3.cubic_expander_linear_bfs_peak_collision",
    "E64Wave12Agent3.sparse_cut_induced_degree_sum",
    "E64Wave12Agent3.cubic_unbounded_n_expander_or_sparse_cut",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main():
    lean_path = Path(sys.argv[1])
    log_path = Path(sys.argv[2])
    out_dir = Path(sys.argv[3])

    src = lean_path.read_text(encoding="utf-8")
    # Strip comments before scanning for forbidden keywords
    src_no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src_no_comments = re.sub(r"--.*", "", src_no_block)

    for forbidden in ["sorry", "admit", "native_decide", r"\baxiom\b"]:
        if re.search(forbidden, src_no_comments):
            raise SystemExit(f"AUDIT FAIL: forbidden token {forbidden} found in {lean_path}")

    log = log_path.read_text(encoding="utf-8")
    # Parse '#print axioms' output (may wrap across lines)
    axioms_map = {}
    pat_deps = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.S)
    for m in pat_deps.finditer(log):
        name = m.group(1).strip()
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        axioms_map[name] = sorted(axs)
    pat_none = re.compile(r"'([^']+)' does not depend on any axioms")
    for m in pat_none.finditer(log):
        axioms_map[m.group(1).strip()] = []

    missing = [t for t in EXPECTED_THEOREMS if t not in axioms_map]
    if missing:
        raise SystemExit(f"AUDIT FAIL: missing audited theorems: {missing}")

    for t in EXPECTED_THEOREMS:
        bad = [a for a in axioms_map[t] if a not in ALLOWED_AXIOMS]
        if bad:
            raise SystemExit(f"AUDIT FAIL: theorem {t} uses disallowed axioms: {bad}")

    report = {
        "status": "PASS",
        "module": "Wave12Agent3ExpanderClosure",
        "audited_count": len(EXPECTED_THEOREMS),
        "source_commit": (out_dir / "source_commit.txt").read_text().strip(),
        "lean_version": (out_dir / "lean_version.txt").read_text().strip(),
        "mathlib_commit": (out_dir / "mathlib_commit.txt").read_text().strip(),
        "axioms": {t: axioms_map[t] for t in EXPECTED_THEOREMS},
        "source_sha256": {
            lean_path.name: hashlib.sha256(lean_path.read_bytes()).hexdigest()
        },
    }
    (out_dir / "audit_report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
