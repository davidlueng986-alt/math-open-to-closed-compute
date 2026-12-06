#!/usr/bin/env python3
"""Cumulative Lean 4.36.0 audit gate for JACOBIAN-C2 (Hadamard supply-chain style).

Checks:
1. No forbidden tokens (`sorry`, `admit`, `axiom `, `import Mathlib`) in any `*.lean` file.
2. Parses `#print axioms` output from stdin (supporting single-line and wrapped axiom lists).
3. Verifies every theorem uses ONLY standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) or none.
4. Verifies exact theorem inventory and count against `EXPECTED_THEOREMS`.
"""

from pathlib import Path
import re
import sys

FORBIDDEN_TOKENS = ["sorry", "admit", "axiom ", "import Mathlib"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_THEOREMS = [
    "JC2FrontierCore.seam2_universal_degree_gap",
    "JC2FrontierCore.q1_cross_channel_annihilation_window",
    "JC2FrontierCore.prime_power_no_coprime_proper_divisors",
    "JC2FrontierCore.g4_pat2b_p2_positivity_master",
    "JC2FrontierCore.m16_w11_newton_polygon_lockout",
    "JC2FrontierCore.control_char_p_and_tame_escape",
]

DEPENDS_RE = re.compile(
    r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
    re.MULTILINE | re.DOTALL,
)
NO_AXIOMS_RE = re.compile(
    r"'([^']+)'\s+does not depend on any axioms",
    re.MULTILINE,
)


def scan_sources(audit_dir: Path) -> list[str]:
    errors: list[str] = []
    lean_files = sorted(audit_dir.glob("*.lean"))
    if not lean_files:
        return [f"No .lean files found in {audit_dir}"]
    for path in lean_files:
        text = path.read_text(encoding="utf-8")
        for token in FORBIDDEN_TOKENS:
            if token in text:
                errors.append(f"{path.name}: forbidden token {token!r} found")
    return errors


def parse_axioms(stdin_text: str) -> tuple[dict[str, set[str]], list[str]]:
    found: dict[str, set[str]] = {}
    errors: list[str] = []

    for match in NO_AXIOMS_RE.finditer(stdin_text):
        thm = match.group(1).strip()
        found[thm] = set()

    for match in DEPENDS_RE.finditer(stdin_text):
        thm = match.group(1).strip()
        raw_list = match.group(2)
        axioms = {ax.strip() for ax in raw_list.split(",") if ax.strip()}
        disallowed = sorted(axioms - ALLOWED_AXIOMS)
        if disallowed:
            errors.append(f"{thm}: disallowed axioms {disallowed}")
        found[thm] = axioms

    return found, errors


def main() -> int:
    audit_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
    stdin_text = sys.stdin.read()

    errors = scan_sources(audit_dir)
    found, ax_errors = parse_axioms(stdin_text)
    errors.extend(ax_errors)

    expected_set = set(EXPECTED_THEOREMS)
    found_set = set(found.keys())

    missing = sorted(expected_set - found_set)
    unexpected = sorted(found_set - expected_set)

    if missing:
        errors.append(f"Missing expected theorems ({len(missing)}): {missing}")
    if unexpected:
        errors.append(f"Unexpected theorems ({len(unexpected)}): {unexpected}")
    if len(found) != len(EXPECTED_THEOREMS):
        errors.append(
            f"Theorem count mismatch: audited {len(found)}, expected {len(EXPECTED_THEOREMS)}"
        )

    if errors:
        print("AUDIT FAILED:")
        for err in errors:
            print(f"  - {err}")
        return 1

    print(
        f"AUDIT PASSED: {len(found)}/{len(EXPECTED_THEOREMS)} GREEN "
        f"(pure Init, zero forbidden tokens, standard axioms only)"
    )
    for thm in EXPECTED_THEOREMS:
        axs = sorted(found[thm])
        ax_label = ", ".join(axs) if axs else "none"
        print(f"  [PASS] {thm} (axioms: {ax_label})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
