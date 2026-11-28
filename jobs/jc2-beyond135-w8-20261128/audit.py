#!/usr/bin/env python3
"""Strict Lean 4 source, log, and axiom audit (handles wrapped #print axioms blocks)."""
import re
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def main() -> None:
    if len(sys.argv) != 3:
        sys.exit("Usage: audit.py <source.lean> <lean.log>")
    src_path, log_path = Path(sys.argv[1]), Path(sys.argv[2])
    src = strip_comments(src_path.read_text(encoding="utf-8"))
    log = log_path.read_text(encoding="utf-8")

    for forbidden in ("sorry", "admit", "native_decide"):
        if re.search(rf"\b{forbidden}\b", src):
            sys.exit(f"FAIL: forbidden token '{forbidden}' in {src_path}")
    if re.search(r"(?m)^\s*axiom\b", src):
        sys.exit(f"FAIL: custom 'axiom' declaration in {src_path}")

    for line in log.splitlines():
        if "error:" in line or "warning:" in line:
            sys.exit(f"FAIL: compiler diagnostic in log: {line}")

    dep_matches = list(re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", log, flags=re.DOTALL))
    no_dep_matches = list(re.finditer(r"does not depend on any axioms", log))
    total = len(dep_matches) + len(no_dep_matches)
    if total == 0:
        sys.exit("FAIL: no #print axioms output found in log")

    for m in dep_matches:
        used = {a.strip() for a in m.group(1).split(",") if a.strip()}
        bad = used - ALLOWED_AXIOMS
        if bad:
            sys.exit(f"FAIL: disallowed axioms {bad} in block: {m.group(0)}")

    print(f"AUDIT PASSED: {total} declarations verified; axioms subset of {sorted(ALLOWED_AXIOMS)}.")


if __name__ == "__main__":
    main()
