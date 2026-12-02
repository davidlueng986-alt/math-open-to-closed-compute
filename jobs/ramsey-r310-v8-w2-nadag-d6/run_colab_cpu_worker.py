#!/usr/bin/env python3
"""Generic Colab 8-vCPU CPU worker for Ramsey R(3,10) V8 closure.

Runs Proof-First Kissat + drat-trim/LRAT on a selectable D6 or D78 slice,
with 8 parallel workers, JSONL checkpoints, resume, and automatic scratch cleanup.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import shutil
import sys
import time
import urllib.request
from pathlib import Path
from multiprocessing import current_process

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
D6_DIR = REPO_ROOT / "jobs" / "ramsey-r310-v8-w2-nadag-d6"
D78_DIR = REPO_ROOT / "jobs" / "ramsey-r310-v8-w2-nadag-d78"
D9_DIR = REPO_ROOT / "jobs" / "ramsey-r310-v8-w2-d9c345"
for p in (D6_DIR, D78_DIR, D9_DIR):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import d6_batch_runner as d6_br
import d6_core_cnf as d6_cnf
import d78_batch_runner as d78_br
import d78_core_cnf as d78_cnf
import run_cloud_v8


def write_atomic_json(path: Path, obj: dict) -> None:
    tmp = path.with_suffix(".tmp")
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(json.dumps(obj, indent=2) + "\n")
        f.flush()
        os.fsync(f.fileno())
    tmp.replace(path)


def solve_task(task: dict) -> dict:
    work = Path(task["work_dir"])
    work.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()
    try:
        if task["kind"] == "D6":
            r = d6_cnf.proof_first_solve_core(
                g6=task["g6"], r=task["r"], q=task["q"], out_dir=work,
                seconds=task["seconds"], t_bounds=tuple(task["t_bounds"]),
                include_i7=True, max_i7=2000,
            )
        else:
            r = d78_cnf.proof_first_solve_core(
                g6=task["g6"], Tstar=task["Tstar"], du=task["du"], dv=task["dv"],
                out_dir=work, seconds=task["seconds"], t_range=task["t_range"],
                include_b2=False, include_i7=True, max_i7=2000, d78_strict=False,
            )
        return {
            "task_id": task["task_id"], "kind": task["kind"],
            "branch_id": task["branch_id"], "eT": task["eT"],
            "status": r.get("status"), "iters": r.get("iters", 0),
            "cuts": r.get("cuts", 0), "solve_seconds": r.get("solve_seconds"),
            "verify_seconds": r.get("verify_seconds"),
            "total_seconds": r.get("total_seconds", round(time.monotonic() - t0, 2)),
            "cnf_sha256": r.get("cnf_sha256"), "drat_sha256": r.get("drat_sha256"),
            "worker": current_process().name,
        }
    except Exception as exc:
        return {
            "task_id": task["task_id"], "kind": task["kind"],
            "branch_id": task["branch_id"], "eT": task["eT"],
            "status": f"ERROR:{type(exc).__name__}:{exc}",
            "worker": current_process().name,
        }
    finally:
        shutil.rmtree(work, ignore_errors=True)


def build_queue(args, gz: Path, work_root: Path) -> list[dict]:
    queue: list[dict] = []
    if args.kind == "D6":
        _, cores = d6_cnf.extract_cores_from_g6(gz, 27, args.e_lo, args.e_hi)
        plan = json.loads((D6_DIR / "out_pruner" / "d6_nadag_plan.json").read_text())
        items = d6_br.build_work_queue(plan, {27: cores})
        items = [it for i, it in enumerate(items) if i % args.num_shards == args.shard_id]
        items = items[args.start_idx:]
        for it in items:
            queue.append({
                "task_id": it["item_id"], "kind": "D6", "branch_id": it["branch_id"],
                "r": it["r"], "q": it["q"], "eT": it["eT"], "g6": it["g6"],
                "t_bounds": it["t_bounds"], "seconds": args.per_core_seconds,
                "work_dir": str(work_root / it["item_id"]),
            })
    else:
        _, cores = d6_cnf.extract_cores_from_g6(gz, 27, args.e_lo, args.e_hi)
        by_e: dict[str, list[tuple[int, str]]] = {}
        for e, g in cores:
            by_e.setdefault(str(e), []).append((e, g))
        manifest = json.loads((D78_DIR / "out_pruner" / "d78_nadag_manifest.json").read_text())
        items = d78_br.build_work_queue(manifest, {"27": by_e}, mode="full")
        if args.branches:
            allow = set(args.branches.split(","))
            items = [it for it in items if it["branch_id"] in allow]
        items = [it for i, it in enumerate(items) if i % args.num_shards == args.shard_id]
        items = items[args.start_idx:]
        for it in items:
            queue.append({
                "task_id": it["work_id"], "kind": "D78", "branch_id": it["branch_id"],
                "Tstar": it["Tstar"], "du": it["du"], "dv": it["dv"],
                "eT": it["eT"], "g6": it["g6"], "t_range": it["t_range"],
                "seconds": args.per_core_seconds,
                "work_dir": str(work_root / it["work_id"]),
            })
    return queue


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--kind", choices=["D6", "D78"], required=True)
    ap.add_argument("--e-lo", type=int, required=True)
    ap.add_argument("--e-hi", type=int, required=True)
    ap.add_argument("--shard-id", type=int, default=0)
    ap.add_argument("--num-shards", type=int, default=1)
    ap.add_argument("--start-idx", type=int, default=0)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--budget-seconds", type=int, default=21600)
    ap.add_argument("--per-core-seconds", type=int, default=900)
    ap.add_argument("--branches", default="")
    ap.add_argument("--out-dir", type=Path, required=True)
    ap.add_argument("--tmp-dir", type=Path, required=True)
    args = ap.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    args.tmp_dir.mkdir(parents=True, exist_ok=True)
    work_root = args.tmp_dir / "work"
    work_root.mkdir(parents=True, exist_ok=True)
    print(f"[COLAB] kind={args.kind} eT={args.e_lo}..{args.e_hi} shard={args.shard_id}/{args.num_shards} start={args.start_idx} workers={args.workers}", flush=True)
    run_cloud_v8.ensure_sat_tools(args.tmp_dir / "tools")

    gz = args.tmp_dir / "r38_27.g6.gz"
    if not gz.exists() or gz.stat().st_size == 0:
        urllib.request.urlretrieve(run_cloud_v8.MCKAY_R38_27_URL, gz)
    queue = build_queue(args, gz, work_root)
    print(f"[COLAB] queued={len(queue)}", flush=True)

    results_log = args.out_dir / "results.jsonl"
    done_ids = set()
    counts = {"CERTIFIED_UNSAT": 0, "CERTIFIED_UNSAT_PRUNER": 0, "VERIFIED_WITNESS": 0, "OPEN_TIMEOUT": 0, "OTHER": 0}
    if results_log.exists():
        for line in results_log.read_text(encoding="utf-8").splitlines():
            try:
                r = json.loads(line)
                done_ids.add(r["task_id"])
                st = r.get("status", "OTHER")
                counts[st if st in counts else "OTHER"] += 1
            except Exception:
                pass
        queue = [t for t in queue if t["task_id"] not in done_ids]
        print(f"[COLAB] resume: {len(queue)} remain", flush=True)

    t0 = time.monotonic()
    done = 0
    recent = []
    ckpt = args.out_dir / "checkpoint.json"

    def checkpoint() -> None:
        summary = {
            "schema": 1, "runner": "colab_cpu_worker", "kind": args.kind,
            "e_range": [args.e_lo, args.e_hi], "shard": [args.shard_id, args.num_shards],
            "start_idx": args.start_idx, "total_queued": len(queue) + done,
            "completed": done, "counts": counts,
            "elapsed_seconds": round(time.monotonic() - t0, 2), "recent": recent[-20:],
        }
        write_atomic_json(ckpt, summary)

    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        futures = {ex.submit(solve_task, t): t for t in queue[: args.workers * 2]}
        it = iter(queue[args.workers * 2:])
        while futures:
            finished, _ = concurrent.futures.wait(futures.keys(), timeout=30, return_when=concurrent.futures.FIRST_COMPLETED)
            for f in finished:
                task = futures.pop(f)
                done += 1
                try:
                    r = f.result()
                except Exception as exc:
                    r = {"task_id": task["task_id"], "kind": task["kind"], "branch_id": task["branch_id"], "eT": task["eT"], "status": f"ERROR:{exc}"}
                st = r.get("status", "OTHER")
                counts[st if st in counts else "OTHER"] += 1
                recent.append(r)
                with open(results_log, "a", encoding="utf-8") as lf:
                    lf.write(json.dumps(r) + "\n")
                if time.monotonic() - t0 < args.budget_seconds - 60:
                    try:
                        nxt = next(it)
                        futures[ex.submit(solve_task, nxt)] = nxt
                    except StopIteration:
                        pass
            if done % 10 == 0 or not futures:
                print(f"[COLAB] {done}/{len(queue)+done} counts={counts} elapsed={round(time.monotonic()-t0,1)}s", flush=True)
                checkpoint()
            if time.monotonic() - t0 >= args.budget_seconds - 60:
                for f in list(futures):
                    f.cancel()
                break
    checkpoint()
    print(json.dumps({"counts": counts, "completed": done}, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
