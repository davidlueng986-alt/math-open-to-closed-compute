#!/usr/bin/env python3
import pathlib
import re
import sys

DIR = pathlib.Path(__file__).parent
LEAN_FILES = [
    "Wave1AuditCore.lean",
    "Wave2AuditCore.lean",
    "Wave3AuditCore.lean",
    "Wave4AuditCore.lean",
    "Wave5AuditCore.lean",
    "Wave6AuditCore.lean",
    "Wave7AuditCore.lean",
    "Wave8AuditCore.lean",
    "Wave9AuditCore.lean",
    "Wave10AuditCore.lean",
    "Wave11AuditCore.lean",
]
EXPECTED_THEOREMS = 41
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_TOKENS = ["sorry", "admit", "axiom ", "import Mathlib"]

for fname in LEAN_FILES:
    fpath = DIR / fname
    src = fpath.read_text(encoding="utf-8")
    for tok in FORBIDDEN_TOKENS:
        if tok in src:
            print(f"FAIL: forbidden token '{tok}' found in {fpath}", file=sys.stderr)
            sys.exit(1)

lean_out = sys.stdin.read()
lines = lean_out.splitlines()

prefixes = tuple(f"'Wave{i}AuditCore." for i in range(1, 12))
merged = []
for line in lines:
    if line.startswith(prefixes):
        merged.append(line.strip())
    elif merged and ("depends on axioms:" in merged[-1]) and not merged[-1].endswith("]"):
        merged[-1] += " " + line.strip()

audited = []
for entry in merged:
    m_none = re.match(r"^'([^']+)' does not depend on any axioms$", entry)
    if m_none:
        name = m_none.group(1)
        print(f"OK: {name} -> []")
        audited.append(name)
        continue
    m_some = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", entry)
    if m_some:
        name = m_some.group(1)
        axs = [a.strip() for a in m_some.group(2).split(",") if a.strip()]
        bad = set(axs) - ALLOWED_AXIOMS
        if bad:
            print(f"FAIL: {name} uses disallowed axioms: {sorted(bad)}", file=sys.stderr)
            sys.exit(1)
        print(f"OK: {name} -> {sorted(axs)}")
        audited.append(name)

if len(audited) != EXPECTED_THEOREMS:
    print(f"FAIL: expected {EXPECTED_THEOREMS} audited theorems, got {len(audited)}", file=sys.stderr)
    sys.exit(1)

print(f"AUDIT PASSED: {len(audited)}/{EXPECTED_THEOREMS} core wall-reducing theorems verified across Waves 1-11 with standard/empty axioms only.")
