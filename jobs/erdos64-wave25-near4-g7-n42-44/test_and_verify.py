#!/usr/bin/env python3
"""Independent verification suite for Wave 25 Near4 g>=7 C++20/OpenMP solver (n=42, 43, 44)."""

import re
import subprocess
import sys
from collections import deque

BIN = sys.argv[1] if len(sys.argv) > 1 else "./near4_g7_w25_siege"


def run_cmd(args, timeout=180):
    res = subprocess.run([BIN] + args, capture_output=True, text=True, timeout=timeout)
    if res.returncode != 0:
        raise RuntimeError(f"Non-zero exit {res.returncode} for {args}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}")
    return res.stdout


def parse_summary(out):
    m = re.search(
        r"NEAR4_G7_W25 n=(\d+) def<=(\d+) eff_def<=(\d+) shard=(\d+)/(\d+) relax=(\d+) "
        r"status=(\w+) wall_sec=([0-9.eE+-]+) roots=(\d+) worklist=(\d+) nodes=(\d+) "
        r"complete_graphs=(\d+) c16_pruned=(\d+) threads=(\d+)",
        out,
    )
    if not m:
        raise RuntimeError(f"Could not parse summary from:\n{out}")
    return {
        "n": int(m.group(1)),
        "def": int(m.group(2)),
        "eff_def": int(m.group(3)),
        "shard_idx": int(m.group(4)),
        "shard_total": int(m.group(5)),
        "relax": int(m.group(6)),
        "status": m.group(7),
        "wall_sec": float(m.group(8)),
        "roots": int(m.group(9)),
        "worklist": int(m.group(10)),
        "nodes": int(m.group(11)),
        "complete_graphs": int(m.group(12)),
        "c16_pruned": int(m.group(13)),
        "threads": int(m.group(14)),
    }


def parse_witness_edges(out):
    for line in out.splitlines():
        if line.startswith("WITNESS_EDGES:"):
            return [(int(u), int(v)) for u, v in re.findall(r"\((\d+),(\d+)\)", line)]
    raise RuntimeError(f"WITNESS_EDGES not found in:\n{out}")


def verify_witness_independent(n, max_def, relax, edges):
    eff_def = max_def if (max_def % 2 == n % 2) else (max_def - 1)
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v, f"Invalid edge {(u, v)}"
        assert v not in adj[u], f"Duplicate edge {(u, v)}"
        adj[u].add(v)
        adj[v].add(u)

    # 1. Degree bounds and independent D2
    d2 = []
    for u in range(n):
        d = len(adj[u])
        assert d in (2, 3), f"Vertex {u} has invalid degree {d}"
        if d == 2:
            d2.append(u)
    assert len(d2) <= eff_def, f"|D2|={len(d2)} exceeds eff_def={eff_def}"
    d2_set = set(d2)
    for u in d2:
        for v in adj[u]:
            assert v not in d2_set, f"Adjacent D2 vertices {u}, {v}"

    # 2. Exact girth >= 7 via BFS
    girth = 999
    for s in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    girth = min(girth, dist[u] + dist[v] + 1)
    assert girth >= 7, f"Girth {girth} < 7!"

    # 3. Exact C8-free check when relax <= 1
    if relax <= 1:
        def has_path_len(curr, target, rem, vis):
            if rem == 0:
                return curr == target
            if rem == 1:
                return target in adj[curr]
            for nxt in adj[curr]:
                if nxt != target and not ((vis >> nxt) & 1):
                    if has_path_len(nxt, target, rem - 1, vis | (1 << nxt)):
                        return True
            return False

        for u, v in edges:
            adj[u].remove(v)
            adj[v].remove(u)
            c8 = has_path_len(u, v, 7, (1 << u) | (1 << v))
            adj[u].add(v)
            adj[v].add(u)
            assert not c8, f"Witness contains C8 on edge {(u, v)}!"
    return girth, len(d2)


def main():
    print(f"Running Wave 25 independent verification on: {BIN}")

    # 1. Differential C16 oracle self-tests
    for n_st in [39, 42]:
        out = run_cmd(["--n", str(n_st), "--self-test-c16"])
        m = re.search(r"SELF_TEST_C16 n=(\d+) checks=(\d+) c16_hits=(\d+) mismatches=(\d+)", out)
        assert m, f"Could not parse self-test output:\n{out}"
        checks, hits, mis = int(m.group(2)), int(m.group(3)), int(m.group(4))
        assert checks == 20000 and hits > 1000 and mis == 0, f"Self-test failed: {out}"
        print(f"PASS differential C16 oracle n={n_st}: checks={checks} c16_hits={hits} mismatches={mis}")

    # 2. Exact UNSAT regressions n=29..33
    for n_reg in [29, 30, 31, 32, 33]:
        out = run_cmd(["--n", str(n_reg), "--split", "8"])
        s = parse_summary(out)
        assert s["status"] == "UNSAT" and s["complete_graphs"] == 0, f"Regression failed at n={n_reg}: {s}"
        print(f"PASS exact UNSAT regression n={n_reg}: nodes={s['nodes']} wall={s['wall_sec']:.4f}s")

    # 3. Positive SAT controls (--relax 1: g>=7, C8-free, C16 allowed) for n=35..44
    relax1_controls = [
        (35, 10, 1000, 2048),
        (37, 10, 1000, 2048),
        (38, 10, 1000, 2048),
        (39, 12, 2000, 8192),
        (40, 12, 4000, 8192),
        (41, 10, 1000, 2048),
        (42, 10, 1900, 2048),
        (43, 12, 3000, 8192),
        (44, 14, 18911, 94557),
    ]
    for n_ctrl, split_d, sh_idx, sh_tot in relax1_controls:
        out = run_cmd([
            "--n", str(n_ctrl), "--relax", "1", "--split", str(split_d),
            "--shard-idx", str(sh_idx), "--shard-total", str(sh_tot),
        ])
        s = parse_summary(out)
        assert s["status"] == "SAT" and s["complete_graphs"] >= 1, f"Control failed at n={n_ctrl}: {s}"
        edges = parse_witness_edges(out)
        girth, d2_cnt = verify_witness_independent(n_ctrl, 4, 1, edges)
        print(f"PASS control n={n_ctrl} relax=1: SAT |E|={len(edges)} |D2|={d2_cnt} girth={girth} C8-free=True wall={s['wall_sec']:.4f}s")

    # 4. Positive SAT controls (--relax 2: g>=7, C8/C16 allowed, exercises c1/a1 root branches) for n=42, 43, 44
    for n_ctrl in [42, 43, 44]:
        out = run_cmd(["--n", str(n_ctrl), "--relax", "2", "--split", "8"])
        s = parse_summary(out)
        assert s["status"] == "SAT" and s["complete_graphs"] >= 1, f"Control relax=2 failed at n={n_ctrl}: {s}"
        edges = parse_witness_edges(out)
        girth, d2_cnt = verify_witness_independent(n_ctrl, 4, 2, edges)
        print(f"PASS control n={n_ctrl} relax=2: SAT |E|={len(edges)} |D2|={d2_cnt} girth={girth} wall={s['wall_sec']:.4f}s")

    # 5. Exact shard-partition invariance (n=31 4-way, n=35 8-way)
    for n_sh, split_d, num_sh in [(31, 8, 4), (35, 10, 8)]:
        full = parse_summary(run_cmd(["--n", str(n_sh), "--split", str(split_d)]))
        empty = parse_summary(run_cmd([
            "--n", str(n_sh), "--split", str(split_d),
            "--shard-idx", "999999", "--shard-total", "1000000",
        ]))
        pre_nodes = empty["nodes"]
        pre_c16 = empty["c16_pruned"]
        tot_work_nodes = 0
        tot_work_c16 = 0
        for idx in range(num_sh):
            sh = parse_summary(run_cmd([
                "--n", str(n_sh), "--split", str(split_d),
                "--shard-idx", str(idx), "--shard-total", str(num_sh),
            ]))
            assert sh["status"] == "UNSAT"
            assert sh["worklist"] == full["worklist"], f"Worklist mismatch on shard {idx}"
            tot_work_nodes += (sh["nodes"] - pre_nodes)
            tot_work_c16 += (sh["c16_pruned"] - pre_c16)
        assert pre_nodes + tot_work_nodes == full["nodes"], (
            f"Exact node invariance failed at n={n_sh}: {pre_nodes + tot_work_nodes} != {full['nodes']}"
        )
        assert pre_c16 + tot_work_c16 == full["c16_pruned"], (
            f"Exact c16 invariance failed at n={n_sh}: {pre_c16 + tot_work_c16} != {full['c16_pruned']}"
        )
        print(
            f"PASS exact shard invariance n={n_sh} ({num_sh} shards): "
            f"worklist={full['worklist']} pre_nodes={pre_nodes} exact_nodes={full['nodes']} exact_c16={full['c16_pruned']}"
        )

    print("ALL INDEPENDENT TESTS PASSED!")


if __name__ == "__main__":
    main()
