#!/usr/bin/env python3
"""Audit Lean 4.36.0 output for HadamardWave5Audit.lean."""
import re
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def main() -> int:
    lean_src = Path(sys.argv[1]).read_text(encoding="utf-8")
    log_text = Path(sys.argv[2]).read_text(encoding="utf-8")

    for tok in ("sorry", "admit", "axiom "):
        if re.search(rf"\b{tok.strip()}\b", lean_src):
            print(f"FAIL: forbidden token {tok!r} found in source")
            return 1

    pattern = re.compile(
        r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
        re.S,
    )
    matches = pattern.findall(log_text)
    if len(matches) < 11:
        print(f"FAIL: expected at least 11 audited theorems, found {len(matches)}")
        return 1

    for name, ax_str in matches:
        axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
        bad = axioms - ALLOWED_AXIOMS
        if bad:
            print(f"FAIL: {name} uses disallowed axioms: {sorted(bad)}")
            return 1
        print(f"OK: {name} -> {sorted(axioms)}")

    print(f"AUDIT PASSED: {len(matches)} theorems verified with standard axioms only.")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
