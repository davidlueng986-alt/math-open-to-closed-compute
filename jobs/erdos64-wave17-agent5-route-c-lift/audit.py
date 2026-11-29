#!/usr/bin/env python3
"""
Strict Lean 4.36.0 compiler & axiom auditor for Wave17Agent5RouteCLift.lean.
Checks:
  1. Zero forbidden tokens (sorry, admit, axiom, native_decide, unsafe, implemented_by, extern).
  2. Clean compilation under -DwarningAsError=true against /opt/mathlib4.
  3. Every target theorem exists and depends ONLY on standard axioms
     {propext, Classical.choice, Quot.sound}.
"""

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

JOB_DIR = Path(__file__).resolve().parent
LEAN_FILE = JOB_DIR / "Wave17Agent5RouteCLift.lean"
MATHLIB_DIR = Path("/opt/mathlib4")
OUT_DIR = Path("out")

THEOREMS = [
    "E64Wave17Agent5.two_cut_lobe_cleavage_yields_strictly_smaller_near2",
    "E64Wave17Agent5.minimal_near2_no_deg3_deep_two_cut",
    "E64Wave17Agent5.minimal_near2_split_defect_obstruction_bound",
    "E64Wave17Agent5.asym_step_shift_exact_identity",
    "E64Wave17Agent5.asym_constant_step_spectrum_and_slope",
    "E64Wave17Agent5.odd_prime_mod_trap_breaking_dichotomy",
    "E64Wave17Agent5.consecutive_port_breaks_odd_prime_trap",
    "E64Wave17Agent5.crossing_bridge_cell_breaks_monotone_mod_p_trap",
    "E64Wave17Agent5.asym_window_cycle_breaks_mod_p_trap",
    "E64Wave17Agent5.asym_ladder_octave_contains_pow2",
    "E64Wave17Agent5.control_system_pow3_separation_infinite_family",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_PATTERNS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bunsafe\b",
    r"\bimplemented_by\b",
    r"\bextern\b",
    r"sorryAx",
]


def strip_comments(src: str) -> str:
    # Remove block comments /- ... -/ and line comments -- ...
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    return src


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    src = LEAN_FILE.read_text(encoding="utf-8")
    code_only = strip_comments(src)

    print("=== Static audit for forbidden tokens ===")
    for pat in FORBIDDEN_PATTERNS:
        m = re.search(pat, code_only)
        if m:
            print(f"FAIL: forbidden token matched pattern {pat}: {m.group(0)}", file=sys.stderr)
            return 1
    print("Static audit PASS (zero forbidden tokens).")

    lean_ver = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(f"Using Mathlib workspace: {MATHLIB_DIR}")
    print(lean_ver)

    print("=== Compiling Wave17Agent5RouteCLift.lean (-DwarningAsError=true) ===")
    res = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", str(LEAN_FILE)],
        cwd=str(MATHLIB_DIR),
        capture_output=True,
        text=True,
    )
    if res.stdout:
        print(res.stdout)
    if res.stderr:
        print(res.stderr, file=sys.stderr)
    if res.returncode != 0:
        print(f"FAIL: Lean compilation failed with exit code {res.returncode}", file=sys.stderr)
        return res.returncode

    print(f"=== Auditing axioms across all {len(THEOREMS)} theorems ===")
    audit_suffix = "\n\n" + "\n".join(f"#print axioms {t}" for t in THEOREMS) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(src + audit_suffix)
        tmp_path = Path(tf.name)

    try:
        res_ax = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", str(tmp_path)],
            cwd=str(MATHLIB_DIR),
            capture_output=True,
            text=True,
        )
    finally:
        tmp_path.unlink(missing_ok=True)

    if res_ax.stdout:
        print(res_ax.stdout)
    if res_ax.stderr:
        print(res_ax.stderr, file=sys.stderr)
    if res_ax.returncode != 0:
        print(f"FAIL: Axiom audit compilation failed with exit code {res_ax.returncode}", file=sys.stderr)
        return res_ax.returncode

    axioms_map = {}
    disallowed = {}
    # Parse lines like: 'E64Wave17Agent5.foo' depends on axioms: [propext, Classical.choice, Quot.sound]
    # or: 'E64Wave17Agent5.foo' does not depend on any axioms
    joined = res_ax.stdout
    for thm in THEOREMS:
        m_none = re.search(rf"'{re.escape(thm)}' does not depend on any axioms", joined)
        m_some = re.search(rf"'{re.escape(thm)}' depends on axioms:\s*\[([^\]]*)\]", joined, flags=re.S)
        if m_none:
            axioms_map[thm] = []
        elif m_some:
            axs = [a.strip() for a in m_some.group(1).split(",") if a.strip()]
            axioms_map[thm] = axs
            bad = [a for a in axs if a not in ALLOWED_AXIOMS]
            if bad:
                disallowed[thm] = bad

    missing = [t for t in THEOREMS if t not in axioms_map]
    sha256 = hashlib.sha256(src.encode("utf-8")).hexdigest()

    report = {
        "status": "PASS" if (not missing and not disallowed) else "FAIL",
        "module": "Wave17Agent5RouteCLift",
        "audited_count": len(THEOREMS),
        "lean_version": lean_ver,
        "missing_theorems": missing,
        "disallowed_axioms": disallowed,
        "axioms": axioms_map,
        "source_sha256": {"Wave17Agent5RouteCLift.lean": sha256},
    }
    print(json.dumps(report, indent=2))
    (OUT_DIR / "audit_result.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    (OUT_DIR / "axioms.txt").write_text(res_ax.stdout, encoding="utf-8")

    if missing or disallowed:
        print("FAIL: Missing theorems or disallowed axioms detected.", file=sys.stderr)
        return 1

    print(f"=== ALL {len(THEOREMS)} THEOREMS VERIFIED GREEN WITH STANDARD AXIOMS ONLY ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
