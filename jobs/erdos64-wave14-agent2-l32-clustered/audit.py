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
    "E64Wave14Agent2." + s for s in (
        "bipartite_no_pow3_cycle",
        "bipartite_taillessCount_pow3_eq_zero",
        "clusterRayleighLB_neg_of_m_ge_41_at_h20",
        "clusterRayleighLB_neg_of_pow2_ge_128_at_h20",
        "unbounded_n_cluster_tailless32_ge_param",
        "unbounded_n_cluster_tailless32_ge_18276867n",
        "nbWalks_eight_card_le_one_of_girth15_noC16",
        "taillessCount_sixteen_eq_zero_of_girth15_noC16",
        "simpleCycleWalkCount15_le_384n_of_girth15_noC16",
        "nonSimpleTaillessCount32_le_16384_W15_of_girth15_noC16",
        "nonSimpleTaillessCount32_le_6291456n_of_girth15_noC16",
        "cubic_girth15_le_668_hasPower",
        "unbounded_n_girth15_clustered_le_240_hasPower",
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
