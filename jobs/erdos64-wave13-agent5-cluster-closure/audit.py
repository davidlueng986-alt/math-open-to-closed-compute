#!/usr/bin/env python3
import hashlib, json, pathlib, re, sys

out = pathlib.Path(sys.argv[1])
modules = sys.argv[2:]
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

audit = {}
for module in modules:
    text = (out / f"{module}.log").read_text()
    assert not re.search(r"(?:error|warning):", text), (module, text)
    for name, values in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
        used = {a.strip() for a in values.split(",") if a.strip()}
        assert used <= allowed, (name, sorted(used))
        audit[name] = sorted(used)
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        audit[name] = []

required = {
    "E64Wave13Agent5." + s for s in (
        "exists_C16_of_four_len4_nbWalks",
        "cubic_girth7_noC8_noC16_edge_C7_le_three",
        "cubic_girth7_noC8_noC16_vertex_C7_le_eight_oriented",
        "simpleCycleWalkCount7_le_8n_of_girth7_noC8_noC16",
        "cubic_girth7_noC8_noC16_ball4_card_ge_38",
        "unbounded_n_girth7_single_cluster_moore_hasPower",
        "unbounded_n_girth7_single_cluster_le_37_hasPower",
        "nonSimpleTaillessCount16_le_144_W7_of_girth7_noC8",
        "nonSimpleTaillessCount16_le_128_W7_of_girth7_noC8_noC16",
        "nonSimpleTaillessCount16_le_1024n_of_girth7_noC8_noC16",
        "cubic_girth7_le_44_hasPower",
        "unbounded_n_girth7_cluster_or_C7_dichotomy_tight",
        "unbounded_n_girth7_cluster_le_40_or_dense_C7",
    )
}
assert required <= set(audit), sorted(required - set(audit))
res = {
    "status": "PASS",
    "modules": modules,
    "audited_count": len(required),
    "source_commit": (out / "source-commit.txt").read_text().strip(),
    "lean_version": (out / "lean-version.txt").read_text().strip(),
    "mathlib_commit": (out / "mathlib-commit.txt").read_text().strip(),
    "axioms": audit,
    "source_sha256": source_hashes,
}
(out / "kernel-audit.json").write_text(json.dumps(res, indent=2) + "\n")
print(json.dumps(res, indent=2))
