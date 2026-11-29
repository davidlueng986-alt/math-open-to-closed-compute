#!/usr/bin/env python3
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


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

    # Extract namespace and all public theorem/lemma names
    ns_match = re.search(r"^\s*namespace\s+([A-Za-z0-9_'.]+)", no_line, flags=re.M)
    ns = ns_match.group(1) if ns_match else ""
    decls = re.findall(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)", no_line, flags=re.M)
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
    for d in decls:
        full = f"{ns}.{d}" if ns else d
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
    for line in aproc.stdout.splitlines():
        m1 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", line.strip())
        m2 = re.match(r"^'([^']+)' does not depend on any axioms", line.strip())
        if m1:
            name = m1.group(1)
            axs = [a.strip() for a in m1.group(2).split(",") if a.strip()]
            axioms_found[name] = axs
            bad_axs = [a for a in axs if a not in ALLOWED_AXIOMS]
            if bad_axs:
                print(f"FAIL: {name} uses disallowed axioms: {bad_axs}", file=sys.stderr)
                return 1
        elif m2:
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
