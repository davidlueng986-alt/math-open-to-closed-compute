#!/usr/bin/env python3
import hashlib, json, pathlib, re, sys

out = pathlib.Path(sys.argv[1])
module = sys.argv[2]
allowed = {"propext", "Classical.choice", "Quot.sound"}

def strip_comments(source):
    result, depth, i = [], 0, 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1; i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1; i += 2
        elif depth:
            i += 1
        elif source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
        else:
            result.append(source[i]); i += 1
    assert depth == 0
    return "".join(result)

source_hashes = {}
for path in sorted((out / "source").glob("*.lean")):
    src = strip_comments(path.read_text())
    for tok in ("sorry", "admit", "axiom", "native_decide"):
        assert not re.search(r"\b" + tok + r"\b", src), (path.name, tok)
    source_hashes[path.name] = hashlib.sha256(path.read_bytes()).hexdigest()

text = (out / f"{module}.log").read_text()
assert not re.search(r"(?:error|warning):", text), text
audit = {}
for name, values in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
    used = {a.strip() for a in values.split(",") if a.strip()}
    assert used <= allowed, (name, sorted(used))
    audit[name] = sorted(used)
for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
    audit[name] = []

required = {
    "E64Wave12Agent4." + s for s in (
        "nbWalk_eq_of_len_add_lt_girth",
        "nbWalks_two_card_le_one_of_girth5",
        "nbWalks_four_card_le_one_of_girth7_noC8",
        "taillessCount_eq_simple_add_nonSimple",
        "nonSimple_cnb16_exists_exit_cycle",
        "nonSimpleTaillessCount16_le_of_girth7_noC8",
        "nonSimpleTaillessCount16_le_of_girth5_noC8",
        "taillessCount_eight_eq_zero_of_girth5_noC8",
        "cubic_girth7_noC8_C16_floor_from_C7",
        "cubic_girth5_noC8_C16_floor_from_C567",
        "cubic_girth7_noC8_hasC16_of_C7_bound",
        "cubic_girth5_noC8_hasC16_of_C567_bound",
        "unbounded_n_girth7_cluster_or_C7_dichotomy",
        "unbounded_n_girth5_cluster_or_C567_dichotomy",
    )
}
assert required <= set(audit), sorted(required - set(audit))
res = {
    "status": "PASS",
    "module": module,
    "audited_count": len(required),
    "source_commit": (out / "source-commit.txt").read_text().strip(),
    "lean_version": (out / "lean-version.txt").read_text().strip(),
    "mathlib_commit": (out / "mathlib-commit.txt").read_text().strip(),
    "axioms": audit,
    "source_sha256": source_hashes,
}
(out / "kernel-audit.json").write_text(json.dumps(res, indent=2) + "\n")
print(json.dumps(res, indent=2))
