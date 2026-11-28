#!/usr/bin/env python3
"""Strict Lean 4 source, log, and axiom audit."""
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

    axiom_lines = [l for l in log.splitlines() if "depends on axioms:" in l or "does not depend on any axioms" in l]
    if not axiom_lines:
        sys.exit("FAIL: no #print axioms output found in log")

    for line in axiom_lines:
        if "does not depend on any axioms" in line:
            continue
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
        if not m:
            sys.exit(f"FAIL: unparseable axiom line: {line}")
        used = {a.strip() for a in m.group(1).split(",") if a.strip()}
        bad = used - ALLOWED_AXIOMS
        if bad:
            sys.exit(f"FAIL: disallowed axioms {bad} in line: {line}")

    print(f"AUDIT PASSED: {len(axiom_lines)} declarations verified; axioms subset of {sorted(ALLOWED_AXIOMS)}.")


if __name__ == "__main__":
    main()
