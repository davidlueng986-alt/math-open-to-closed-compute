#!/usr/bin/env python3
import hashlib
import json
import os
import re
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_THEOREMS = [
    "E64Wave16Agent3.deficit_handshaking_identity",
    "E64Wave16Agent3.deficit_parity_eq_order_parity",
    "E64Wave16Agent3.forest_deficit_lower_bound",
    "E64Wave16Agent3.subcubic_def_le_four_not_forest",
    "E64Wave16Agent3.min_deg_two_deficit_eq_card_deg2",
    "E64Wave16Agent3.leaf_and_isolated_deletion_deficit_drop",
    "E64Wave16Agent3.bridge_split_deficit_forcing",
    "E64Wave16Agent3.adjacent_deg2_deletion_deficit_preserved",
    "E64Wave16Agent3.two_cut_split_deficit_forcing",
    "E64Wave16Agent3.branch2a_smoothing_and_cyclomatic_bounds",
    "E64Wave16Agent3.near1_bridge_doubling_cubic",
    "E64Wave16Agent3.w18_control_system_separation_witness",
]

def main():
    if len(sys.argv) != 5:
        print("Usage: audit.py <lean_file> <lean_log> <out_json> <meta_json>", file=sys.stderr)
        sys.exit(2)
    lean_file, lean_log, out_json, meta_json = sys.argv[1:5]
    src = open(lean_file, "r", encoding="utf-8").read()
    log = open(lean_log, "r", encoding="utf-8").read()
    meta = json.load(open(meta_json, "r", encoding="utf-8"))

    # Ban sorry, admit, native_decide, axiom declarations in source
    for banned in [r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"^\s*axiom\s+"]:
        if re.search(banned, src, flags=re.MULTILINE):
            raise SystemExit(f"AUDIT FAIL: banned pattern {banned} found in {lean_file}")

    axioms = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
        name = m.group(1)
        ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
        axioms[name] = ax_list
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", log):
        axioms[m.group(1)] = []

    for thm in EXPECTED_THEOREMS:
        if thm not in axioms:
            raise SystemExit(f"AUDIT FAIL: missing #print axioms for {thm}")
        bad = [a for a in axioms[thm] if a not in ALLOWED_AXIOMS]
        if bad:
            raise SystemExit(f"AUDIT FAIL: {thm} uses disallowed axioms {bad}")

    sha = hashlib.sha256(src.encode("utf-8")).hexdigest()
    result = {
        "status": "PASS",
        "module": "Wave16Agent3ClusterInternal",
        "audited_count": len(EXPECTED_THEOREMS),
        "source_commit": meta.get("source_commit", ""),
        "lean_version": meta.get("lean_version", ""),
        "mathlib_commit": meta.get("mathlib_commit", ""),
        "axioms": {k: axioms[k] for k in EXPECTED_THEOREMS},
        "source_sha256": {os.path.basename(lean_file): sha},
    }
    os.makedirs(os.path.dirname(out_json), exist_ok=True)
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(result, f, indent=2)
    print(json.dumps(result, indent=2))

if __name__ == "__main__":
    main()
