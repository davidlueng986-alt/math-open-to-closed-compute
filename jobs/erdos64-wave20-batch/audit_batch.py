#!/usr/bin/env python3
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def extract_decls(no_line: str) -> list[str]:
    ns_stack: list[str] = []
    decls: list[str] = []
    for line in no_line.splitlines():
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_'.]+)", line)
        if m_ns:
            ns_stack.extend(m_ns.group(1).split("."))
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z0-9_'.]+)", line)
        if m_end:
            parts = m_end.group(1).split(".")
            if len(parts) <= len(ns_stack) and ns_stack[-len(parts):] == parts:
                del ns_stack[-len(parts):]
            continue
        m_decl = re.match(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", line)
        if m_decl:
            name = m_decl.group(1)
            full = ".".join(ns_stack + [name]) if ns_stack else name
            decls.append(full)
    return decls


def main() -> int:
    if len(sys.argv) != 2:
        print("Usage: audit_batch.py <path/to/File.lean>", file=sys.stderr)
        return 2
    lean_path = os.path.abspath(sys.argv[1])
    with open(lean_path, "r", encoding="utf-8") as f:
        src = f.read()

    sha256 = hashlib.sha256(src.encode("utf-8")).hexdigest()
    # Strip comments before scanning for forbidden tokens
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    no_line = re.sub(r"--[^\n]*", "", no_block)
    for bad in ("sorry", "admit", "native_decide"):
        if re.search(rf"\b{bad}\b", no_line):
            print(f"FAIL: forbidden token '{bad}' found in {lean_path}", file=sys.stderr)
            return 1
    if re.search(r"^\s*axiom\b", no_line, flags=re.M):
        print(f"FAIL: custom 'axiom' declaration found in {lean_path}", file=sys.stderr)
        return 1

    # Extract all public theorem/lemma names with full nested namespace stack
    decls = extract_decls(no_line)
    if not decls:
        print(f"FAIL: no theorem/lemma declarations found in {lean_path}", file=sys.stderr)
        return 1

    # Step 1: Compile with -DwarningAsError=true
    print(f"=== Compiling {os.path.basename(lean_path)} ({len(decls)} declarations) ===", flush=True)
    cproc = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", lean_path],
        cwd="/opt/mathlib4",
        capture_output=True,
        text=True,
    )
    if cproc.returncode != 0:
        print("COMPILE FAILED:", file=sys.stderr)
        print(cproc.stdout, file=sys.stderr)
        print(cproc.stderr, file=sys.stderr)
        return cproc.returncode
    print("COMPILE PASS (zero warnings, zero errors)", flush=True)

    # Step 2: Print axioms for all declarations
    axiom_lines = [src, "", "-- === AUTO AXIOM AUDIT ==="]
    for full in decls:
        axiom_lines.append(f"#print axioms {full}")
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write("\n".join(axiom_lines) + "\n")
        tmp_path = tf.name

    try:
        aproc = subprocess.run(
            ["lake", "env", "lean", tmp_path],
            cwd="/opt/mathlib4",
            capture_output=True,
            text=True,
        )
    finally:
        os.unlink(tmp_path)

    if aproc.returncode != 0:
        print("AXIOM CHECK FAILED:", file=sys.stderr)
        print(aproc.stdout, file=sys.stderr)
        print(aproc.stderr, file=sys.stderr)
        return aproc.returncode

    axioms_found = {}
    for m1 in re.finditer(r"'([^\s]+)' depends on axioms:\s*\[([^\]]*)\]", aproc.stdout, flags=re.S):
        name = m1.group(1)
        axs = [a.strip() for a in m1.group(2).split(",") if a.strip()]
        axioms_found[name] = axs
        bad_axs = [a for a in axs if a not in ALLOWED_AXIOMS]
        if bad_axs:
            print(f"FAIL: {name} uses disallowed axioms: {bad_axs}", file=sys.stderr)
            return 1
    for m2 in re.finditer(r"'([^\s]+)' does not depend on any axioms", aproc.stdout):
        axioms_found[m2.group(1)] = []

    if len(axioms_found) != len(decls):
        print(f"FAIL: expected {len(decls)} axiom reports, got {len(axioms_found)}", file=sys.stderr)
        return 1

    summary = {
        "file": os.path.basename(lean_path),
        "sha256": sha256,
        "status": "PASS",
        "audited_count": len(decls),
        "allowed_axioms_only": True,
    }
    print(json.dumps(summary, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
