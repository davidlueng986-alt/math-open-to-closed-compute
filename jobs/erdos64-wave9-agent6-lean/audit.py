#!/usr/bin/env python3
import json
import re
import subprocess
import sys
from pathlib import Path

THEOREMS = [
    "E64Wave9Agent6.exists_pow2_in_dyadic_interval",
    "E64Wave9Agent6.exists_pow2_in_strict_dyadic_interval",
    "E64Wave9Agent6.ap_step1_dyadic_forcing",
    "E64Wave9Agent6.ap_step2_dyadic_forcing",
    "E64Wave9Agent6.pow2_mod3_nonzero",
    "E64Wave9Agent6.ap_step3_dyadic_forcing",
    "E64Wave9Agent6.pow2_mod5_nonzero",
    "E64Wave9Agent6.ap_step5_dyadic_forcing",
    "E64Wave9Agent6.c7_ring_obstruction_I_impossible",
    "E64Wave9Agent6.c7_ring_obstruction_II_III_no_4r",
    "E64Wave9Agent6.c7_ring_caseA_solution",
    "E64Wave9Agent6.c7_ring_caseB_solution",
    "E64Wave9Agent6.c7_pow2_ring_exact_classification",
    "E64Wave9Agent6.c7_ring_n3_ge_3_always_forces_pow2",
    "E64Wave9Agent6.c7_ring_mixed_n2_n3_always_forces_pow2",
    "E64Wave9Agent6.walkOfChain_isCycle",
    "E64Wave9Agent6.c7_block_two_arcs",
    "E64Wave9Agent6.segment_ring_realizes_simple_cycle",
    "E64Wave9Agent6.c7_good_pow2_ring_forces_pow2_cycle",
    "E64Wave9Agent6.independent_detour_realizes_ap",
    "E64Wave9Agent6.independent_detours_force_pow2_cycle",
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
        "module": "Wave9Agent6DyadicDetourC7",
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
