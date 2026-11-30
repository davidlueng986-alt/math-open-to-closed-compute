#!/usr/bin/env python3
"""Audit Lean 4.36.0 output for HadamardWave6Audit.lean."""
import re
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_THEOREMS = 15


def main() -> int:
    lean_src = Path(sys.argv[1]).read_text(encoding="utf-8")
    log_text = Path(sys.argv[2]).read_text(encoding="utf-8")

    for tok in ("sorry", "admit", "axiom "):
        if re.search(rf"\b{tok.strip()}\b", lean_src):
            print(f"FAIL: forbidden token {tok!r} found in source")
            return 1

    dep_pat = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.S)
    none_pat = re.compile(r"'([^']+)'\s+does not depend on any axioms")

    verified = 0
    for name, ax_str in dep_pat.findall(log_text):
        axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
        bad = axioms - ALLOWED_AXIOMS
        if bad:
            print(f"FAIL: {name} uses disallowed axioms: {sorted(bad)}")
            return 1
        print(f"OK: {name} -> {sorted(axioms)}")
        verified += 1

    for name in none_pat.findall(log_text):
        print(f"OK: {name} -> [] (no axioms)")
        verified += 1

    if verified < EXPECTED_THEOREMS:
        print(f"FAIL: expected at least {EXPECTED_THEOREMS} audited theorems, found {verified}")
        return 1

    print(f"AUDIT PASSED: {verified}/{EXPECTED_THEOREMS} theorems verified with standard/empty axioms only.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
