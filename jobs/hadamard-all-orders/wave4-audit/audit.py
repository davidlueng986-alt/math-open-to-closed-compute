#!/usr/bin/env python3
"""Static axiom & escape-hatch audit for HadamardWave4Audit.lean."""
import re
import sys
from pathlib import Path

FORBIDDEN = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bunsafe\b",
    r"\bimplemented_by\b",
    r"\bextern\b",
]

def main() -> int:
    path = Path(sys.argv[1])
    text = path.read_text(encoding="utf-8")
    for pat in FORBIDDEN:
        m = re.search(pat, text)
        if m:
            print(f"AUDIT FAILED: forbidden token matched {pat!r} at pos {m.start()}")
            return 1
    theorems = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", text, flags=re.M)
    print(f"AUDIT PASSED: {len(theorems)} theorems checked, zero forbidden tokens.")
    for t in theorems:
        print(f"  - {t}")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
