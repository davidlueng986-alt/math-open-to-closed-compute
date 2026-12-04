#!/usr/bin/env python3
"""Coverage report over ALL remote branches: which of the 448 farm units are DONE / claimed / free.
Usage: python3 unit_farm/aggregate.py   (run inside the repo; does a git fetch first)"""
import json, subprocess, sys
from collections import Counter
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import unit_worker as w

w.sync_remote()
done, bad = {}, {}
for ref in w.git("for-each-ref", "--format=%(refname)", "refs/remotes/origin/").stdout.split():
    if ref.endswith("/HEAD"):
        continue
    rel = str((w.HERE / "results").relative_to(w.REPO))
    for f in w.git("ls-tree", "--name-only", ref, rel + "/", check=False).stdout.split():
        if f.endswith(".json"):
            d = json.loads(w.git("show", f"{ref}:{f}", check=False).stdout or "{}")
            if d.get("status") == "DONE" and d.get("certified_lrat") == d.get("items_expected"):
                done.setdefault(d["unit"], []).append((d["agent"], ref, d["full_digest_sha256"]))
            elif d.get("unit"):
                bad.setdefault(d["unit"], []).append((d.get("agent"), d.get("n_not_closed")))
seen = w.read_all_claims("__none__")
units = w.all_units()
st = Counter("done" if u in done else w.unit_state(seen.get(u, {}), "__none__", unit=u) for u in units)
print("units:", dict(st), "of", len(units))
dup = {u: v for u, v in done.items() if len({x[2] for x in v}) > 1}
print("units with conflicting digests across agents (investigate!):", list(dup) or "none")
print("INCOMPLETE units (open/failed items):", {u: v for u, v in bad.items() if u not in done} or "none")
for e, k in w.GRID.items():
    n = sum(1 for i in range(k) if f"e{e}-K{k}-i{i:03d}" in done)
    print(f"  e(T)={e}: {n}/{k} units done  (~{n * 100 // k}%)")
