#!/usr/bin/env python3
import json
import re
import subprocess
import sys
from pathlib import Path

THEOREMS = [
    "E64Wave11Agent2.cubic_deleteEdge_isNear2",
    "E64Wave11Agent2.cutEdges_deleteEdge_card_eq_of_same_side",
    "E64Wave11Agent2.cutEdges_deleteEdge_card_ge",
    "E64Wave11Agent2.cubic_3ec_deleteEdge_twoEdgeConn",
    "E64Wave11Agent2.cubic_3ec_deleteEdge_twoCut_separates_ports",
    "E64Wave11Agent2.subcubic_twoEdgeConn_no_cutVertex",
    "E64Wave11Agent2.uv_cycle_cross_bridge_cut_ge_one",
    "E64Wave11Agent2.uv_theta_cycle_space_identity",
    "E64Wave11Agent2.uv_theta_even_parity_dichotomy",
    "E64Wave11Agent2.k4_subdivision_seven_cycles_parity",
    "E64Wave11Agent2.exists_pow2_in_dyadic_interval",
    "E64Wave11Agent2.exists_pow2_in_even_dyadic_interval",
    "E64Wave11Agent2.brown_complete_subset_sums",
    "E64Wave11Agent2.even_brown_complete_subset_sums",
    "E64Wave11Agent2.signed_detour_brown_interval",
    "E64Wave11Agent2.signed_detour_dyadic_octave_forcing",
    "E64Wave11Agent2.signed_detour_even_octave_forcing",
    "E64Wave11Agent2.egrob_signed_detour_slack_edge_avoidance",
    "E64Wave11Agent2.isCycle_of_support_tail_nodup",
    "E64Wave11Agent2.SlotChain.evalWalk_isCycle",
    "E64Wave11Agent2.SlotChain.hasPow2Cycle_of_slotChain_brown",
    "E64Wave11Agent2.SlotChain.hasPow2Cycle_of_slotChain_evenBrown",
    "E64Wave11Agent2.SlotChain.no_hitting_edge_of_slotChain",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    lean_file = Path(sys.argv[1]).resolve()
    out_json = Path(sys.argv[2]).resolve()
    mathlib_dir = Path("/opt/mathlib4")

    lean_ver = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(lean_ver)
    print(f"Using Mathlib workspace: {mathlib_dir}")

    res = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", str(lean_file)],
        cwd=str(mathlib_dir),
        text=True,
        capture_output=True,
    )
    if res.stdout:
        print(res.stdout)
    if res.stderr:
        print(res.stderr, file=sys.stderr)
    if res.returncode != 0:
        print(f"ERROR: Lean compilation failed with exit code {res.returncode}", file=sys.stderr)
        return res.returncode

    src = lean_file.read_text(encoding="utf-8")
    if re.search(r"\bsorry\b", src) or re.search(r"\bnative_decide\b", src):
        print("ERROR: Forbidden token (sorry / native_decide) detected in source!", file=sys.stderr)
        return 1

    audit_file = out_json.parent / "_AxiomAudit.lean"
    audit_src = src + "\n" + "\n".join(f"#print axioms {t}" for t in THEOREMS) + "\n"
    audit_file.write_text(audit_src, encoding="utf-8")

    ares = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", str(audit_file)],
        cwd=str(mathlib_dir),
        text=True,
        capture_output=True,
    )
    if ares.stdout:
        print(ares.stdout)
    if ares.stderr:
        print(ares.stderr, file=sys.stderr)
    if ares.returncode != 0:
        print(f"ERROR: Axiom audit failed with exit code {ares.returncode}", file=sys.stderr)
        return ares.returncode

    text = ares.stdout
    axioms_map = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.DOTALL):
        thm = m.group(1).strip()
        axs = [x.strip() for x in m.group(2).split(",") if x.strip()]
        axioms_map[thm] = sorted(axs)
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
        axioms_map[m.group(1).strip()] = []

    missing = [t for t in THEOREMS if t not in axioms_map]
    disallowed = {
        t: [a for a in axs if a not in ALLOWED_AXIOMS]
        for t, axs in axioms_map.items()
        if any(a not in ALLOWED_AXIOMS for a in axs)
    }

    report = {
        "status": "PASS" if (not missing and not disallowed) else "FAIL",
        "module": "Wave11Agent2EGRobCore",
        "audited_count": len(THEOREMS),
        "lean_version": lean_ver,
        "missing_theorems": missing,
        "disallowed_axioms": disallowed,
        "axioms": axioms_map,
    }
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0 if report["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
