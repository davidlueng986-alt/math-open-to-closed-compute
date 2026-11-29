#!/usr/bin/env python3
"""
Strict Lean 4.36.0 axiom and hygiene auditor for Wave16Agent5GiantTutteBridge.lean.
Verifies:
  1. Zero forbidden tokens (sorry, admit, axiom, native_decide, unsafe, implemented_by, extern).
  2. Every audited theorem compiles cleanly under -DwarningAsError=true.
  3. Every audited theorem depends ONLY on standard axioms: {propext, Classical.choice, Quot.sound}.
"""

import json
import os
import re
import subprocess
import sys
import hashlib

THEOREMS = [
    "E64Wave16Agent5.isCycle_of_support_tail_nodup_of_three_le",
    "E64Wave16Agent5.giant_bridge_degree_sum_identity",
    "E64Wave16Agent5.giant_bridge_tree_impossibility",
    "E64Wave16Agent5.single_giant_bridge_non_tree_of_n_gt_2L_sub_4",
    "E64Wave16Agent5.exists_cycle_of_card_edges_ge_card_verts",
    "E64Wave16Agent5.giant_bridge_contains_internal_cycle",
    "E64Wave16Agent5.three_legged_prism_fourteen_cycles",
    "E64Wave16Agent5.three_legged_prism_sum_and_box_identities",
    "E64Wave16Agent5.even_interval_contains_pow2",
    "E64Wave16Agent5.three_legged_prism_hasPower_of_even_octave_span",
    "E64Wave16Agent5.control_system_even_interval_separates_pow2_from_pow3",
    "E64Wave16Agent5.three_legged_prism_no_two_separator",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_PATTERNS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bunsafe\b",
    r"implemented_by",
    r"@\[extern",
]

def main():
    job_dir = os.path.dirname(os.path.abspath(__file__))
    lean_file = os.path.join(job_dir, "Wave16Agent5GiantTutteBridge.lean")
    with open(lean_file, "r", encoding="utf-8") as f:
        src = f.read()

    src_no_comments = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src_no_comments = re.sub(r"--[^\n]*", "", src_no_comments)
    for pat in FORBIDDEN_PATTERNS:
        if re.search(pat, src_no_comments):
            print(f"FAIL: forbidden token matching {pat} found in {lean_file}")
            sys.exit(1)

    sha256 = hashlib.sha256(src.encode("utf-8")).hexdigest()
    mathlib_dir = "/opt/mathlib4"
    print(f"Using Mathlib workspace: {mathlib_dir}")

    check_path = os.path.join(job_dir, "_audit_check.lean")
    lines = [src, ""]
    for thm in THEOREMS:
        lines.append(f"#print axioms {thm}")
    with open(check_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")

    try:
        ver = subprocess.check_output(["lean", "--version"], text=True).strip()
        print(ver)
        proc = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", check_path],
            cwd=mathlib_dir,
            capture_output=True,
            text=True,
        )
        print(proc.stdout)
        if proc.stderr:
            print(proc.stderr, file=sys.stderr)
        if proc.returncode != 0:
            print(f"FAIL: lean exited with code {proc.returncode}")
            sys.exit(proc.returncode)
    finally:
        if os.path.exists(check_path):
            os.remove(check_path)

    axioms_map = {}
    pattern = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.S)
    for m in pattern.finditer(proc.stdout):
        name = m.group(1).strip()
        ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
        axioms_map[name] = sorted(ax_list)

    missing = [t for t in THEOREMS if t not in axioms_map]
    disallowed = {}
    for t, axs in axioms_map.items():
        bad = [a for a in axs if a not in ALLOWED_AXIOMS]
        if bad:
            disallowed[t] = bad

    status = "PASS" if (not missing and not disallowed) else "FAIL"
    report = {
        "status": status,
        "module": "Wave16Agent5GiantTutteBridge",
        "audited_count": len(THEOREMS),
        "lean_version": ver,
        "missing_theorems": missing,
        "disallowed_axioms": disallowed,
        "axioms": axioms_map,
        "source_sha256": {"Wave16Agent5GiantTutteBridge.lean": sha256},
    }
    os.makedirs("out", exist_ok=True)
    with open("out/audit_report.json", "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(json.dumps(report, indent=2))
    if status != "PASS":
        sys.exit(1)

if __name__ == "__main__":
    main()
