#!/usr/bin/env python3
"""Audit Lean 4.36.0 core output across Waves 1-12 (46 theorems)."""
import re
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_TOKENS = ("sorry", "admit", "axiom ", "unsafe", "implemented_by", "extern")
EXPECTED_THEOREMS = 46


def main() -> int:
    src_dir = Path(sys.argv[1])
    log_path = Path(sys.argv[2])
    log_text = log_path.read_text(encoding="utf-8")

    lean_files = sorted(src_dir.glob("Wave*AuditCore.lean"))
    if len(lean_files) != 12:
        print(f"FAIL: expected 12 Wave*AuditCore.lean files, found {len(lean_files)}")
        return 1

    for lf in lean_files:
        text = lf.read_text(encoding="utf-8")
        for tok in FORBIDDEN_TOKENS:
            if re.search(rf"\b{tok.strip()}\b", text):
                print(f"FAIL: forbidden token {tok!r} found in {lf.name}")
                return 1

    dep_pat = re.compile(
        r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
        re.S,
    )
    none_pat = re.compile(r"'([^']+)'\s+does not depend on any axioms")

    seen = []
    for line in log_text.splitlines():
        m1 = dep_pat.search(line)
        if m1:
            name, ax_str = m1.group(1), m1.group(2)
            axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
            bad = axioms - ALLOWED_AXIOMS
            if bad:
                print(f"FAIL: {name} uses disallowed axioms: {sorted(bad)}")
                return 1
            seen.append((name, sorted(axioms)))
            continue
        m2 = none_pat.search(line)
        if m2:
            seen.append((m2.group(1), []))

    if len(seen) != EXPECTED_THEOREMS:
        print(f"FAIL: expected {EXPECTED_THEOREMS} audited theorems, found {len(seen)}")
        return 1

    for name, axioms in seen:
        print(f"OK: {name} -> {axioms}")

    print(
        f"AUDIT PASSED: {len(seen)}/{EXPECTED_THEOREMS} core wall-reducing theorems "
        "verified across Waves 1-12 with standard/empty axioms only."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
