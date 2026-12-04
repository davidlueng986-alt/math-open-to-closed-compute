#!/usr/bin/env python3
r"""Multi-agent work-unit farm for the D6 r=5 fixed-core closure (e(T)=89..92).

Work grid (fixed; every agent must use exactly this):
    e(T)=89 -> K=56 units, 90 -> K=128, 91 -> K=160, 92 -> K=104     (448 units, ~3.8k items each, ~1 h/unit/core)
    unit id  = "e{e}-K{K}-i{i:03d}"  = d6_batch_runner.py --e-lo e --e-hi e --num-shards K --shard-id i
Items = (branch Q6..Q9) x (core of McKay r38_27.g6.gz with e(T)=e). Item order is deterministic given the plan
and the census file (sha256 9a2e9723...cc7b5), so units are disjoint and complete.

Coordination (no shared branch needed):
    * Each agent owns ONE file  unit_farm/claims/<agent>.json  on its own branch.  Claims of others are read
      from ALL remote branches (git fetch + git show), so branch restrictions do not matter.
    * claim -> push -> re-fetch -> if an EARLIER claim (claimed_at, agent) for the same unit exists elsewhere,
      yield.  A claim not finished within STALE_HOURS is reclaimable by anyone.
    * Results: unit_farm/results/<unit>.json (summary) + <unit>.jsonl.gz (per-item ids/status/hashes).
Soundness: a unit is DONE only if every item is CERTIFIED_UNSAT with lrat_verified=true. Anything else
(timeout, failure, witness) makes the unit INCOMPLETE, never a closure; a VERIFIED_WITNESS is copied under
unit_farm/results/witness/ and must be re-verified independently before it is believed.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import threading
import time
from datetime import datetime, timedelta, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
JOB = HERE.parent
REPO = Path(subprocess.check_output(["git", "-C", str(HERE), "rev-parse", "--show-toplevel"], text=True).strip())
REL_CLAIMS = str((HERE / "claims").relative_to(REPO))
GRID = {89: 56, 90: 128, 91: 160, 92: 104}
if os.environ.get("FARM_TEST_GRID"):  # smoke tests only, e.g. {"85": 4}
    GRID = {int(k): v for k, v in json.loads(os.environ["FARM_TEST_GRID"]).items()}
G6_SHA256 = "9a2e9723342872c95327c5bc194f5d22764b87f079047bcffcba359abf5cc7b5"
STALE_HOURS = 14
GIT_LOCK = threading.Lock()
CLAIM_LOCK = threading.RLock()
RESUMABLE = set()  # my own claimed/running units from an earlier (crashed/finished-chunk) session


def now():
    return datetime.now(timezone.utc)


def iso(t):
    return t.strftime("%Y-%m-%dT%H:%M:%SZ")


def all_units():
    return [f"e{e}-K{k}-i{i:03d}" for e, k in GRID.items() for i in range(k)]


def parse_unit(u):
    e, k, i = u.split("-")
    return int(e[1:]), int(k[1:]), int(i[1:])


def git(*a, check=True):
    return subprocess.run(["git", "-C", str(REPO), *a], text=True, capture_output=True, check=check)


def branch():
    return git("rev-parse", "--abbrev-ref", "HEAD").stdout.strip()


def sync_remote():
    git("fetch", "-q", "origin", "+refs/heads/*:refs/remotes/origin/*", check=False)


def read_all_claims(agent):
    """{unit: [ (claimed_at, agent, status) ... ]} from every remote branch + my local file."""
    seen = {}
    blobs = []
    refs = git("for-each-ref", "--format=%(refname)", "refs/remotes/origin/").stdout.split()
    for ref in refs:
        if ref.endswith("/HEAD"):
            continue
        ls = git("ls-tree", "--name-only", ref, f"{REL_CLAIMS}/", check=False).stdout.split()
        for f in ls:
            if f.endswith(".json"):
                blobs.append(git("show", f"{ref}:{f}", check=False).stdout)
    mine = HERE / "claims" / f"{agent}.json"
    if mine.exists():
        blobs.append(mine.read_text())
    for b in blobs:
        try:
            d = json.loads(b)
        except Exception:
            continue
        for c in d.get("claims", []):
            seen.setdefault(c["unit"], {})[(c["claimed_at"], d["agent"])] = c.get("status", "claimed")
    return seen


def unit_state(entries, me, t=None, unit=None):
    """'done' | 'taken' | 'free' for one unit given its claim entries."""
    t = t or now()
    live = False
    for (at, ag), st in entries.items():
        if st == "done":
            return "done"
        if st in ("claimed", "running") and ag == me and unit in RESUMABLE:
            continue
        if st in ("claimed", "running") and (ag == me or t - datetime.strptime(at, "%Y-%m-%dT%H:%M:%SZ").replace(
                tzinfo=timezone.utc) < timedelta(hours=STALE_HOURS)):
            live = True
    return "taken" if live else "free"


class Claims:
    def __init__(self, agent):
        self.agent = agent
        self.path = HERE / "claims" / f"{agent}.json"
        self.data = json.loads(self.path.read_text()) if self.path.exists() else dict(agent=agent, claims=[])

    def save(self):
        with CLAIM_LOCK:
            self.path.parent.mkdir(parents=True, exist_ok=True)
            tmp = self.path.with_suffix(".tmp")
            tmp.write_text(json.dumps(self.data, indent=1) + "\n")
            tmp.replace(self.path)

    def set(self, unit, status, **extra):
        with CLAIM_LOCK:
            for c in self.data["claims"]:
                if c["unit"] == unit:
                    c["status"] = status
                    c.update(extra)
                    return
            self.data["claims"].append(dict(unit=unit, claimed_at=iso(now()), status=status, **extra))


def commit_push(paths, msg, retries=5):
    if os.environ.get("FARM_NO_PUSH"):
        return True
    with GIT_LOCK:
        git("add", "-f", *[str(p) for p in paths])
        if git("diff", "--cached", "--quiet", check=False).returncode == 0:
            return True
        git("commit", "-q", "-m", msg + "\n\nCo-Authored-By: Claude <noreply@anthropic.com>")
        br = branch()
        for k in range(retries):
            r = git("push", "-q", "-u", "origin", f"HEAD:refs/heads/{br}", check=False)
            if r.returncode == 0:
                return True
            git("fetch", "-q", "origin", br, check=False)
            git("merge", "--no-edit", "-q", "FETCH_HEAD", check=False)
            time.sleep(2 ** k)
        print("WARNING: push failed; results stay local, retry later", file=sys.stderr)
        return False


def pick_and_claim(agent, claims, n, order):
    sync_remote()
    seen = read_all_claims(agent)
    free = [u for u in order if unit_state(seen.get(u, {}), agent, unit=u) == "free"]
    mine = free[:n]
    if not mine:
        return []
    for u in mine:
        claims.set(u, "claimed")
    claims.save()
    commit_push([claims.path], f"farm: {agent} claims {len(mine)} units ({mine[0]}..{mine[-1]})")
    sync_remote()
    seen = read_all_claims(agent)
    won = []
    for u in mine:  # earliest (claimed_at, agent) wins
        first = min(seen[u])
        if first[1] == agent or u in RESUMABLE:
            won.append(u)
            RESUMABLE.discard(u)
        else:
            claims.set(u, "yielded")
    claims.save()
    return won


def run_unit(unit, g6, workdir, jobs_env):
    e, k, i = parse_unit(unit)
    out = workdir / unit
    cmd = [sys.executable, "-B", str(JOB / "d6_batch_runner.py"), "--plan", str(JOB / "out_pruner/d6_nadag_plan.json"),
           "--g6-file", str(g6), "--out-dir", str(out), "--mode", "full", "--num-shards", str(k), "--shard-id", str(i),
           "--e-lo", str(e), "--e-hi", str(e), "--budget-seconds", "19800", "--per-core-seconds", "300"]
    last = -1
    for _ in range(6):  # budget chunks; resume from checkpoint until complete or no progress
        with open(workdir / f"{unit}.log", "a") as log:
            subprocess.run(cmd, cwd=JOB, env=jobs_env, stdout=log, stderr=subprocess.STDOUT)
        ck = json.loads((out / "checkpoint.json").read_text())
        done = sum(1 for r in ck["results"] if r.get("status") != "OPEN_TIMEOUT")
        if done >= ck["shard_work_items"] or done == last:
            break
        last = done
    return out


def summarize(unit, out, agent):
    ck = json.loads((out / "checkpoint.json").read_text())
    res = {r["item_id"]: r for r in ck["results"]}
    n_expect = ck["shard_work_items"]
    bad = [r for r in res.values() if not (r.get("status") == "CERTIFIED_UNSAT" and r.get("lrat_verified"))]
    wit = [r for r in res.values() if r.get("status") == "VERIFIED_WITNESS"]
    ok = len(res) == n_expect and not bad
    rows = sorted(res.values(), key=lambda r: r["item_id"])
    h = hashlib.sha256()
    lines = []
    for r in rows:
        h.update(f'{r["item_id"]}|{r.get("cnf_sha256")}|{r.get("drat_sha256")}|{r.get("lrat_sha256")}\n'.encode())
        lines.append(json.dumps([r["item_id"], r.get("status"), bool(r.get("lrat_verified")),
                                 (r.get("cnf_sha256") or "")[:16], (r.get("drat_sha256") or "")[:16],
                                 (r.get("lrat_sha256") or "")[:16]], separators=(",", ":")))
    rd = HERE / "results"
    rd.mkdir(exist_ok=True)
    with gzip.open(rd / f"{unit}.jsonl.gz", "wt") as f:
        f.write("\n".join(lines) + "\n")
    summ = dict(unit=unit, agent=agent, finished_at=iso(now()), items_expected=n_expect, items_done=len(res),
                certified_lrat=len(rows) - len(bad), not_closed=[dict(r, meta=None) for r in bad][:50],
                n_not_closed=len(bad), status="DONE" if ok else "INCOMPLETE", full_digest_sha256=h.hexdigest(),
                g6_sha256=G6_SHA256)
    (rd / f"{unit}.json").write_text(json.dumps(summ, indent=1) + "\n")
    paths = [rd / f"{unit}.jsonl.gz", rd / f"{unit}.json"]
    for r in wit:  # a witness is the critical event: keep everything needed to re-verify it
        wd = rd / "witness" / unit
        wd.mkdir(parents=True, exist_ok=True)
        src = out / r["item_id"]
        for f in src.glob("*"):
            if f.is_file() and f.stat().st_size < 5_000_000 and f.suffix not in (".drat", ".lrat"):
                shutil.copy(f, wd / f"{r['item_id']}__{f.name}")
        paths.append(wd)
    return summ, paths


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--agent", required=True, help="unique agent id, e.g. claude-ccr-cbbee35e (also the claims filename)")
    ap.add_argument("--g6-file", type=Path, required=True)
    ap.add_argument("--workdir", type=Path, required=True)
    ap.add_argument("--procs", type=int, default=os.cpu_count() or 1)
    ap.add_argument("--max-units", type=int, default=10**6, help="stop after claiming this many units in total")
    ap.add_argument("--start", default="first", help="'first' or 'last' end of the unit list, or 'hash' (rotate by agent hash)")
    ap.add_argument("--layers", default=",".join(map(str, GRID)))
    ap.add_argument("--list", action="store_true", help="only print claim/done status and exit")
    a = ap.parse_args()

    sha = hashlib.sha256(a.g6_file.read_bytes()).hexdigest()
    if sha != G6_SHA256:
        sys.exit(f"census sha256 mismatch: {sha} != {G6_SHA256} (wrong/corrupt r38_27.g6.gz)")
    layers = {int(x) for x in a.layers.split(",")}
    order = [u for u in all_units() if parse_unit(u)[0] in layers]
    if a.start == "last":
        order = order[::-1]
    elif a.start == "hash":
        r = int(hashlib.sha256(a.agent.encode()).hexdigest(), 16) % len(order)
        order = order[r:] + order[:r]
    sync_remote()
    seen = read_all_claims(a.agent)
    if a.list:
        from collections import Counter
        c = Counter(unit_state(seen.get(u, {}), a.agent, unit=u) for u in all_units())
        print(dict(c), "of", len(all_units()))
        return
    a.workdir.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, RAMSEY_MAX_SHARDS="256")
    claims = Claims(a.agent)
    RESUMABLE.update(c["unit"] for c in claims.data["claims"] if c["status"] in ("claimed", "running"))
    order = [u for u in order if u in RESUMABLE] + [u for u in order if u not in RESUMABLE]
    total = 0
    with cf.ThreadPoolExecutor(a.procs) as ex:
        pending = set()

        def job(u):
            claims.set(u, "running")
            out = run_unit(u, a.g6_file, a.workdir, env)
            summ, paths = summarize(u, out, a.agent)
            claims.set(u, "done" if summ["status"] == "DONE" else "incomplete", finished_at=summ["finished_at"])
            claims.save()
            commit_push([claims.path, *paths], f"farm: {a.agent} {u} {summ['status']} "
                        f"({summ['certified_lrat']}/{summ['items_expected']} LRAT-certified)")
            print(f"[{iso(now())}] {u}: {summ['status']} {summ['certified_lrat']}/{summ['items_expected']}", flush=True)
            if any(r.get("status") == "VERIFIED_WITNESS" for r in json.loads((out / "checkpoint.json").read_text())["results"]):
                print("!!! VERIFIED_WITNESS in", u, "- STOP and verify independently", flush=True)
            return summ

        while True:
            while len(pending) < a.procs and total < a.max_units:
                got = pick_and_claim(a.agent, claims, 1, order)
                if not got:
                    break
                total += 1
                pending.add(ex.submit(job, got[0]))
            if not pending:
                break
            done, pending = cf.wait(pending, return_when=cf.FIRST_COMPLETED)
            for d in done:
                d.result()
    print("no more free units for this agent" if total < a.max_units else "max-units reached")


if __name__ == "__main__":
    main()
