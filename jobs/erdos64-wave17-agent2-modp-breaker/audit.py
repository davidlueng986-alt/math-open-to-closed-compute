#!/usr/bin/env python3
import hashlib
import json
import os
import re
import subprocess
import sys

THEOREMS = [
    "E64Wave17Agent2.theta_mod_p_rigidity",
    "E64Wave17Agent2.theta_detour_delta_rigidity",
    "E64Wave17Agent2.interlacing_two_ear_mod_p_escape",
    "E64Wave17Agent2.minimum_arc_ear_descent_contradiction",
    "E64Wave17Agent2.p_subdivision_control_all_cycles_div_p",
    "E64Wave17Agent2.bipartite_even_cycle_mod_p_escape",
    "E64Wave17Agent2.even_cycle_same_parity_ear_rigidity",
    "E64Wave17Agent2.even_cycle_interlacing_odd_ears_rigidity",
    "E64Wave17Agent2.even_cycle_gap2_or_c4_excludes_all_odd_p",
    "E64Wave17Agent2.mod_p_residue_diversity_at_least_two",
    "E64Wave17Agent2.coprime_even_adjusters_cover_all_mod_p_residues",
    "E64Wave17Agent2.chevalley_warning_control_blindness",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main():
    lean_file = os.path.abspath(sys.argv[1])
    out_dir = os.path.abspath(sys.argv[2])
    os.makedirs(out_dir, exist_ok=True)

    with open(lean_file, "r", encoding="utf-8") as f:
        src = f.read()

    # Forbidden tokens check
    for tok in ["sorry", "admit", "native_decide", "axiom "]:
        if re.search(rf"\b{re.escape(tok.strip())}\b", re.sub(r"/-.*?-/", "", src, flags=re.S)):
            # Also strip line comments
            cleaned = re.sub(r"/-.*?-/", "", src, flags=re.S)
            cleaned = re.sub(r"--.*", "", cleaned)
            if re.search(rf"\b{re.escape(tok.strip())}\b", cleaned):
                raise SystemExit(f"FORBIDDEN TOKEN DETECTED: {tok}")

    # Build temporary axiom-check file
    check_file = os.path.join(out_dir, "_AxiomCheck.lean")
    with open(check_file, "w", encoding="utf-8") as f:
        f.write(src + "\n")
        for thm in THEOREMS:
            f.write(f"#print axioms {thm}\n")

    proc = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", check_file],
        cwd="/opt/mathlib4",
        capture_output=True,
        text=True,
        check=True,
    )
    output = proc.stdout + "\n" + proc.stderr
    print(output.strip())

    axioms_map = {}
    for line in output.splitlines():
        m = re.match(r"'([^']+)' depends on axioms: \[(.*)\]", line.strip())
        if m:
            name = m.group(1)
            axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
            axioms_map[name] = axs
        m2 = re.match(r"'([^']+)' does not depend on any axioms", line.strip())
        if m2:
            axioms_map[m2.group(1)] = []

    for thm in THEOREMS:
        if thm not in axioms_map:
            raise SystemExit(f"MISSING AXIOM REPORT FOR: {thm}")
        bad = [a for a in axioms_map[thm] if a not in ALLOWED_AXIOMS]
        if bad:
            raise SystemExit(f"FORBIDDEN AXIOMS IN {thm}: {bad}")

    sha256 = hashlib.sha256(src.encode("utf-8")).hexdigest()
    lean_ver = subprocess.check_output(["lean", "--version"], text=True).strip()
    mathlib_commit = subprocess.check_output(
        ["git", "-C", "/opt/mathlib4", "rev-parse", "HEAD"], text=True
    ).strip()
    source_commit = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()

    report = {
        "status": "PASS",
        "module": "Wave17Agent2ModPBreaker",
        "audited_count": len(THEOREMS),
        "source_commit": source_commit,
        "lean_version": lean_ver,
        "mathlib_commit": mathlib_commit,
        "axioms": axioms_map,
        "source_sha256": {os.path.basename(lean_file): sha256},
    }
    report_path = os.path.join(out_dir, "audit_report.json")
    with open(report_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
