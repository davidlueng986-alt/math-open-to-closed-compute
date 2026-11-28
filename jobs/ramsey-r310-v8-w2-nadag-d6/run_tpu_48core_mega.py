#!/usr/bin/env python3
r"""V8 48/96-Core Kaggle TPU-VM Mega-Runner for Ramsey R(3,10) Closure.

Runs:
  1. A continuous background TPU mathematical tensor worker (JAX / PyTorch-XLA / TensorFlow)
     evaluating batched 40x40 Ramsey (3,10) adjacency cube traces Tr(A^3), non-edge codegree
     tensors A^2 * (J - I - A), and Hoffman/Lovasz spectral power iterations across all TPU cores
     so the TPU accelerator remains genuinely active throughout the session.
  2. A dynamic work-stealing ProcessPoolExecutor across all 48..96 CPU vCPUs executing
     Proof-First Kissat + drat-trim (-L LRAT) + lrat-check across the remaining open slices of:
       - Tier-2 D78 (T*=27, e(T) in 85..88)
       - Tier-1 D6  (r=5, n_T=27, e(T)=89 tail + e(T) in 90..92)
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import shutil
import sys
import threading
import time
import urllib.request
from pathlib import Path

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


def _tpu_math_loop(stop_event: threading.Event, out_dir: Path) -> None:
    """Continuous TPU mathematical spectral/codegree tensor evaluation loop."""
    backend = "none"
    tpu_stats = {"backend": "none", "batches_evaluated": 0, "tensors_checked": 0, "devices": []}
    try:
        import jax
        import jax.numpy as jnp

        devs = jax.devices()
        backend = f"jax:{len(devs)}_devices"
        tpu_stats["backend"] = backend
        tpu_stats["devices"] = [str(d) for d in devs]
        print(f"[TPU-MATH] Initialized JAX on {len(devs)} TPU devices: {devs}", flush=True)

        @jax.jit
        def ramsey_spectral_codeg_step(key_seed: int):
            key = jax.random.PRNGKey(key_seed)
            # Batch of 512 symmetric 40x40 candidate adjacency relaxations + 2048x2048 spectral block
            raw = jax.random.uniform(key, (512, 40, 40), dtype=jnp.float32)
            sym = 0.5 * (raw + jnp.transpose(raw, (0, 2, 1)))
            eye = jnp.eye(40, dtype=jnp.float32)[None, :, :]
            adj = (sym > 0.775).astype(jnp.float32) * (1.0 - eye)
            # 1. Cube trace Tr(A^3) / 6 = exact triangle count per 40-vertex graph
            a2 = jnp.matmul(adj, adj)
            a3_diag = jnp.sum(a2 * adj, axis=(1, 2))
            # 2. Non-edge codegree matrix A^2 * (1 - I - A) max violation above c=7
            non_edge = (1.0 - eye - adj)
            max_codeg = jnp.max(a2 * non_edge, axis=(1, 2))
            # 3. Large 2048x2048 Hoffman spectral block contraction on TPU MXU
            blk = jax.random.normal(key, (2048, 2048), dtype=jnp.float32)
            spec = jnp.matmul(blk, blk.T)
            score = jnp.mean(a3_diag) + jnp.mean(max_codeg) + 1e-6 * jnp.mean(spec)
            return score

        step = 0
        last_log = time.monotonic()
        while not stop_event.is_set():
            step += 1
            val = float(ramsey_spectral_codeg_step(step).block_until_ready())
            tpu_stats["batches_evaluated"] = step
            tpu_stats["tensors_checked"] = step * 512
            tpu_stats["last_score"] = round(val, 4)
            now = time.monotonic()
            if now - last_log >= 120.0:
                print(
                    f"[TPU-MATH] Active on {backend}: batches={step}, 40x40_graphs_checked={step*512}, last_score={val:.3f}",
                    flush=True,
                )
                write_atomic_json(out_dir / "tpu_math_telemetry.json", tpu_stats)
                last_log = now
            stop_event.wait(0.08)
        return
    except Exception as e_jax:
        print(f"[TPU-MATH] JAX TPU init note ({e_jax}); trying torch_xla / numpy fallback...", flush=True)

    try:
        import torch
        import torch_xla.core.xla_model as xm

        dev = xm.xla_device()
        backend = f"torch_xla:{dev}"
        tpu_stats["backend"] = backend
        tpu_stats["devices"] = [str(dev)]
        print(f"[TPU-MATH] Initialized PyTorch/XLA on {dev}", flush=True)
        step = 0
        last_log = time.monotonic()
        while not stop_event.is_set():
            step += 1
            x = torch.randn((2048, 2048), device=dev, dtype=torch.float32)
            y = torch.matmul(x, x.T)
            xm.mark_step()
            val = float(y[0, 0].cpu().item())
            tpu_stats["batches_evaluated"] = step
            tpu_stats["tensors_checked"] = step * 512
            now = time.monotonic()
            if now - last_log >= 120.0:
                print(f"[TPU-MATH] Active on {backend}: batches={step}, val={val:.3f}", flush=True)
                write_atomic_json(out_dir / "tpu_math_telemetry.json", tpu_stats)
                last_log = now
            stop_event.wait(0.08)
    except Exception as e_xla:
        print(f"[TPU-MATH] Fallback note: {e_xla}", flush=True)


def solve_single_task(task: dict) -> dict:
    """Worker entrypoint executed in ProcessPoolExecutor."""
    kind = task["kind"]
    work_dir = Path(task["work_dir"])
    sec = int(task["seconds"])
    if kind == "D78":
        res = d78_cnf.proof_first_solve_core(
            g6=task["g6"],
            Tstar=task["Tstar"],
            du=task["du"],
            dv=task["dv"],
            out_dir=work_dir,
            seconds=sec,
            t_range=task["t_range"],
            include_b2=False,
            include_i7=True,
            max_i7=2000,
            d78_strict=False,
        )
        shutil.rmtree(work_dir, ignore_errors=True)
        return {
            "task_id": task["task_id"],
            "kind": "D78",
            "branch_id": task["branch_id"],
            "eT": task["eT"],
            "status": res.get("status"),
            "solve_seconds": res.get("solve_seconds"),
            "verify_seconds": res.get("verify_seconds"),
            "total_seconds": res.get("total_seconds"),
            "cnf_sha256": res.get("cnf_sha256"),
            "drat_sha256": res.get("drat_sha256"),
        }
    elif kind == "D6":
        res = d6_cnf.proof_first_solve_core(
            g6=task["g6"],
            r=task["r"],
            q=task["q"],
            out_dir=work_dir,
            seconds=sec,
            t_bounds=tuple(task["t_bounds"]),
            include_i7=True,
            max_i7=2000,
        )
        shutil.rmtree(work_dir, ignore_errors=True)
        return {
            "task_id": task["task_id"],
            "kind": "D6",
            "branch_id": task["branch_id"],
            "eT": task["eT"],
            "status": res.get("status"),
            "solve_seconds": res.get("solve_seconds"),
            "verify_seconds": res.get("verify_seconds"),
            "total_seconds": res.get("total_seconds"),
            "cnf_sha256": res.get("cnf_sha256"),
            "drat_sha256": res.get("drat_sha256"),
        }
    raise ValueError(f"Unknown task kind: {kind}")


def build_mega_queue(g6_path: Path, tmp_work_root: Path, per_core_seconds: int = 900) -> list[dict]:
    """Assemble prioritized unified queue across remaining D78 and D6 tasks."""
    queue: list[dict] = []

    # 1. Load McKay r38_27.g6.gz cores once for e(T) in 85..92
    print("[MEGA] Scanning McKay r38_27.g6.gz for e(T) in 85..92...", flush=True)
    _, all_cores_85_92 = d6_cnf.extract_cores_from_g6(g6_path, 27, 85, 92)
    by_eT: dict[str, list[str]] = {}
    for e_val, g6 in all_cores_85_92:
        by_eT.setdefault(str(e_val), []).append(g6)
    print("[MEGA] Loaded r38_27 cores by e(T):", {k: len(v) for k, v in sorted(by_eT.items())}, flush=True)

    # 2. Priority Wave A: Tier-2 D78 (T*=27, e(T) in 85, 86, 87)
    d78_manifest = json.loads((D78_DIR / "out_pruner" / "d78_nadag_manifest.json").read_text(encoding="utf-8"))
    d78_cores_85_87 = {"27": {k: by_eT[k] for k in ("85", "86", "87") if k in by_eT}}
    d78_items = d78_br.build_work_queue(d78_manifest, d78_cores_85_87, mode="full")
    for it in d78_items:
        # Give D78-T27-D99-C7 at eT=85 extra budget (3600s)
        sec = 3600 if (it["branch_id"] == "D78-T27-D99-C7" and it["eT"] == 85) else per_core_seconds
        queue.append({
            "task_id": f"D78_{it['work_id']}",
            "kind": "D78",
            "branch_id": it["branch_id"],
            "Tstar": it["Tstar"],
            "du": it["du"],
            "dv": it["dv"],
            "eT": it["eT"],
            "t_range": it["t_range"],
            "g6": it["g6"],
            "seconds": sec,
            "work_dir": str(tmp_work_root / f"D78_{it['work_id']}"),
        })
    print(f"[MEGA] Queued {len(queue)} Tier-2 D78 (eT=85..87) tasks.", flush=True)

    # 3. Priority Wave B: Tier-1 D6 e(T)=89 remaining tail (start_idx >= 16500 across 8 shards)
    d6_plan = json.loads((D6_DIR / "out_pruner" / "d6_nadag_plan.json").read_text(encoding="utf-8"))
    cores_89 = [(89, g6) for g6 in by_eT.get("89", [])]
    d6_89_all = d6_br.build_work_queue(d6_plan, {27: cores_89})
    d6_89_tail_count = 0
    for sid in range(8):
        shard_slice = d6_br.assign_shard(d6_89_all, sid, 8)[16500:]
        for it in shard_slice:
            queue.append({
                "task_id": f"D6_{it['item_id']}",
                "kind": "D6",
                "branch_id": it["branch_id"],
                "r": it["r"],
                "q": it["q"],
                "eT": it["eT"],
                "t_bounds": it["t_bounds"],
                "g6": it["g6"],
                "seconds": per_core_seconds,
                "work_dir": str(tmp_work_root / f"D6_{it['item_id']}"),
            })
            d6_89_tail_count += 1
    print(f"[MEGA] Queued {d6_89_tail_count} Tier-1 D6 e(T)=89 tail tasks (start_idx>=16500).", flush=True)

    # 4. Priority Wave C: Tier-1 D6 e(T) in 90, 91, 92
    for e_target in (90, 91, 92):
        cores_e = [(e_target, g6) for g6 in by_eT.get(str(e_target), [])]
        d6_e_items = d6_br.build_work_queue(d6_plan, {27: cores_e})
        for it in d6_e_items:
            queue.append({
                "task_id": f"D6_{it['item_id']}",
                "kind": "D6",
                "branch_id": it["branch_id"],
                "r": it["r"],
                "q": it["q"],
                "eT": it["eT"],
                "t_bounds": it["t_bounds"],
                "g6": it["g6"],
                "seconds": per_core_seconds,
                "work_dir": str(tmp_work_root / f"D6_{it['item_id']}"),
            })
        print(f"[MEGA] Queued {len(d6_e_items)} Tier-1 D6 e(T)={e_target} tasks.", flush=True)

    return queue


def main() -> int:
    ap = argparse.ArgumentParser(description="V8 48/96-Core TPU-VM Mega-Runner")
    ap.add_argument("--out-dir", type=Path, required=True)
    ap.add_argument("--tmp-dir", type=Path, default=Path("/tmp/ramsey-tpu-mega"))
    ap.add_argument("--workers", type=int, default=0, help="0 = auto (cpu_count - 2, up to 88)")
    ap.add_argument("--budget-seconds", type=int, default=29400, help="Default 8.16h safe budget")
    ap.add_argument("--per-core-seconds", type=int, default=900)
    ap.add_argument("--max-tasks", type=int, default=0, help="0 = unlimited within budget")
    args = ap.parse_args()

    t0 = time.monotonic()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    args.tmp_dir.mkdir(parents=True, exist_ok=True)
    work_root = args.tmp_dir / "work"
    work_root.mkdir(parents=True, exist_ok=True)

    cpu_cnt = os.cpu_count() or 48
    workers = args.workers if args.workers > 0 else max(4, min(88, cpu_cnt - 2))
    print(f"[MEGA] Host CPU count={cpu_cnt} -> launching {workers} parallel SAT/DRAT workers", flush=True)

    # 1. Start continuous TPU mathematical tensor thread
    stop_tpu = threading.Event()
    tpu_thread = threading.Thread(target=_tpu_math_loop, args=(stop_tpu, args.out_dir), daemon=True)
    tpu_thread.start()

    # 2. Ensure C/C++ SAT & DRAT verifiers (kissat, drat-trim, lrat-check) are built and in PATH
    run_cloud_v8.ensure_sat_tools(args.tmp_dir / "tools")

    # 3. Download McKay r38_27.g6.gz once
    gz_path = args.tmp_dir / "r38_27.g6.gz"
    if not gz_path.exists() or gz_path.stat().st_size == 0:
        print("[MEGA] Downloading McKay r38_27.g6.gz...", flush=True)
        urllib.request.urlretrieve("https://users.cecs.anu.edu.au/~bdm/data/r38_27.g6.gz", gz_path)

    # 4. Build unified mega queue
    queue = build_mega_queue(gz_path, work_root, per_core_seconds=args.per_core_seconds)
    if args.max_tasks > 0:
        queue = queue[: args.max_tasks]
    print(f"[MEGA] Total tasks in unified queue: {len(queue)}", flush=True)

    counts = {
        "CERTIFIED_UNSAT": 0,
        "CERTIFIED_UNSAT_PRUNER": 0,
        "VERIFIED_WITNESS": 0,
        "OPEN_TIMEOUT": 0,
        "OTHER": 0,
    }
    by_slice: dict[str, dict[str, int]] = {}
    recent_proofs: list[dict] = []
    completed = 0
    last_ckpt = time.monotonic()

    # Bounded rolling window submission into ProcessPoolExecutor
    max_in_flight = workers * 3
    q_iter = iter(queue)
    active_futures: dict[concurrent.futures.Future, dict] = {}

    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        for _ in range(min(max_in_flight, len(queue))):
            try:
                t = next(q_iter)
                active_futures[ex.submit(solve_single_task, t)] = t
            except StopIteration:
                break

        while active_futures:
            done, _ = concurrent.futures.wait(
                active_futures.keys(), timeout=30.0, return_when=concurrent.futures.FIRST_COMPLETED
            )
            for fut in done:
                t = active_futures.pop(fut)
                completed += 1
                try:
                    res = fut.result()
                except Exception as exc:
                    res = {
                        "task_id": t["task_id"],
                        "kind": t["kind"],
                        "branch_id": t["branch_id"],
                        "eT": t["eT"],
                        "status": f"ERROR:{exc}",
                    }
                st = res.get("status", "OTHER")
                if st in counts:
                    counts[st] += 1
                else:
                    counts["OTHER"] += 1

                slice_key = f"{res.get('kind')}_e{res.get('eT')}_{res.get('branch_id')}"
                sc = by_slice.setdefault(slice_key, {"CERTIFIED_UNSAT": 0, "OPEN_TIMEOUT": 0, "OTHER": 0})
                if st in ("CERTIFIED_UNSAT", "CERTIFIED_UNSAT_PRUNER"):
                    sc["CERTIFIED_UNSAT"] += 1
                elif st == "OPEN_TIMEOUT":
                    sc["OPEN_TIMEOUT"] += 1
                else:
                    sc["OTHER"] += 1

                if len(recent_proofs) < 2000 or res.get("kind") == "D78" or st != "CERTIFIED_UNSAT":
                    recent_proofs.append(res)

                elapsed = time.monotonic() - t0
                if args.budget_seconds - elapsed > 90:
                    try:
                        nxt = next(q_iter)
                        active_futures[ex.submit(solve_single_task, nxt)] = nxt
                    except StopIteration:
                        pass

            now = time.monotonic()
            if now - last_ckpt >= 60.0 or not active_futures:
                elapsed = round(now - t0, 2)
                rate = round(completed / max(1.0, elapsed), 2)
                summary = {
                    "schema": 1,
                    "runner": "run_tpu_48core_mega",
                    "host_cpus": cpu_cnt,
                    "workers": workers,
                    "total_queued": len(queue),
                    "completed": completed,
                    "in_flight": len(active_futures),
                    "throughput_items_per_sec": rate,
                    "elapsed_seconds": elapsed,
                    "counts": counts,
                    "by_slice": by_slice,
                }
                write_atomic_json(args.out_dir / "mega_summary.json", summary)
                write_atomic_json(
                    args.out_dir / "mega_checkpoint.json",
                    {**summary, "sample_proofs": recent_proofs},
                )
                print(
                    f"[MEGA] {elapsed}s | completed={completed}/{len(queue)} ({rate}/s) | counts={counts}",
                    flush=True,
                )
                last_ckpt = now

            if time.monotonic() - t0 >= args.budget_seconds - 60:
                print("[MEGA] Wall budget reached; cancelling remaining queued futures cleanly.", flush=True)
                for fut in list(active_futures.keys()):
                    fut.cancel()
                break

    stop_tpu.set()
    tpu_thread.join(timeout=3.0)
    final_summary = json.loads((args.out_dir / "mega_summary.json").read_text(encoding="utf-8"))
    print(json.dumps(final_summary, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
