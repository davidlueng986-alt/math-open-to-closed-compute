#!/usr/bin/env python3
import json
import re
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_DECLS = [
    "JC2.Wave5TwoAdic.Height4Sol.theorem_A_no_integral_solution",
    "JC2.Wave5TwoAdic.Height4Sol.theorem_B_part1_no_beta_neg_one",
    "JC2.Wave5TwoAdic.Height4Sol.theorem_subcase2_unified_odd",
    "JC2.Wave5TwoAdic.Height4Sol.theorem_subcase2_impossible_odd",
    "JC2.Wave5TwoAdic.Height4Sol.theorem_B_part2_no_beta_zero_EP_neg32_odd",
]

def main():
    lean_path = Path(sys.argv[1])
    log_path = Path(sys.argv[2])
    src = lean_path.read_text(encoding="utf-8")
    log = log_path.read_text(encoding="utf-8")

    # Strip comments before checking for sorry/admit/axiom
    src_no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src_clean = re.sub(r"--.*", "", src_no_block)
    for bad in [r"\bsorry\b", r"\badmit\b", r"^\s*axiom\b"]:
        if re.search(bad, src_clean, flags=re.M):
            raise SystemExit(f"AUDIT FAILED: forbidden token matching {bad!r} found in {lean_path}")

    axioms = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log, flags=re.S):
        decl = m.group(1)
        ax_list = [x.strip() for x in m.group(2).split(",") if x.strip()]
        axioms[decl] = ax_list
        disallowed = set(ax_list) - ALLOWED_AXIOMS
        if disallowed:
            raise SystemExit(f"AUDIT FAILED: {decl} depends on disallowed axioms {sorted(disallowed)}")

    missing = [d for d in EXPECTED_DECLS if d not in axioms]
    if missing:
        raise SystemExit(f"AUDIT FAILED: missing #print axioms entries for {missing}")

    print(json.dumps({
        "status": "PASS",
        "file": str(lean_path),
        "axioms": axioms,
    }, indent=2))

if __name__ == "__main__":
    main()
