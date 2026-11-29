#!/usr/bin/env python3
"""Independent Exact Verifier for Wave 12 Agent 6 (Erdős #64 Target III)."""

from __future__ import annotations

import json
import sys
from collections import deque
from pathlib import Path


def build_adj(n: int, edges: list[list[int]]) -> list[list[int]]:
    adj = [[] for _ in range(n)]
    seen = set()
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v, f"Invalid edge {(u, v)}"
        e = (min(u, v), max(u, v))
        assert e not in seen, f"Duplicate edge {e}"
        seen.add(e)
        adj[u].append(v)
        adj[v].append(u)
    return adj


def compute_girth(n: int, adj: list[list[int]]) -> int:
    best = n + 1
    for s in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if 2 * dist[u] + 1 >= best:
                break
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = dist[u] + 1
                    par[w] = u
                    q.append(w)
                elif par[u] != w:
                    best = min(best, dist[u] + dist[w] + 1)
    return best


def is_3_edge_connected(n: int, edges: list[list[int]]) -> bool:
    adj = build_adj(n, edges)

    def has_bridge(skip: tuple[int, int] | None = None) -> bool:
        disc = [0] * n
        low = [0] * n
        timer = [0]
        found = [False]
        sys.setrecursionlimit(max(2000, n * 5))

        def dfs(u: int, p: int) -> None:
            timer[0] += 1
            disc[u] = low[u] = timer[0]
            for w in adj[u]:
                if skip and ((u == skip[0] and w == skip[1]) or (u == skip[1] and w == skip[0])):
                    continue
                if w == p:
                    continue
                if disc[w]:
                    low[u] = min(low[u], disc[w])
                else:
                    dfs(w, u)
                    low[u] = min(low[u], low[w])
                    if low[w] > disc[u]:
                        found[0] = True
                        return
                if found[0]:
                    return

        dfs(0, -1)
        return found[0] or timer[0] != n

    if has_bridge(None):
        return False
    for u, v in edges:
        if has_bridge((u, v)):
            return False
    return True


def count_cycles_exact(n: int, adj: list[list[int]], length: int) -> int:
    if length > n:
        return 0
    half = length // 2
    total = 0
    forb = 0
    for s in range(n - length + 1):
        by_end: dict[int, list[int]] = {}
        stack = [(s, 0, 1 << s)]
        while stack:
            u, d, mask = stack.pop()
            if d == half:
                req = (1 << s) | (1 << u)
                lst = by_end.setdefault(u, [])
                for pm in lst:
                    if (mask & pm) == req:
                        total += 1
                lst.append(mask)
                continue
            for w in adj[u]:
                bw = 1 << w
                if not (forb & bw) and not (mask & bw):
                    stack.append((w, d + 1, mask | bw))
        forb |= 1 << s
    return total


def main() -> None:
    if len(sys.argv) < 2:
        print("Usage: verify_wave12_agent6.py <results.json>")
        sys.exit(1)
    data = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
    print(f"=== Independent Exact Verification of {sys.argv[1]} ===")
    print(f"Mode: {data['mode']} | Wall: {data['wall_seconds']}s | A1 jobs: {data['attack1_jobs']} | A2 jobs: {data['attack2_jobs']}")
    print(f"Simultaneous (C8=0, C16=0): {data['simultaneous_c8_c16_zero_count']}")
    print(f"Sharpest C16 at C8=0: {data['sharpest_c16_at_c8_zero']} ({data['sharpest_c16_family']}, n={data['sharpest_c16_n']})")
    print(f"C8=0 Odd-Octave violators: {data['c8_zero_odd_octave_violators_count']}")
    print(f"Min odd_margin at C8=0: overall={data['min_odd_margin_c8_zero_overall']} ({data['min_odd_margin_c8_zero_overall_family']}), "
          f"zero-s2c={data['min_odd_margin_c8_zero_nos2c']} ({data['min_odd_margin_c8_zero_nos2c_family']})")

    # Verify top 20 sharpest Attack 1 extremizers (sorted by (c8, c16))
    a1 = sorted(data.get("attack1_best_per_family", []), key=lambda x: (x["c8"], x["c16"], x["n"]))
    checked_a1 = 0
    for w in a1[:20]:
        n = w["n"]
        edges = w["edges"]
        adj = build_adj(n, edges)
        degs = [len(adj[v]) for v in range(n)]
        assert degs[0] == 2 and degs[1] == 2 and all(d == 3 for d in degs[2:]), f"Bad degrees on {w['family']}"
        h_edges = edges + [[0, 1]]
        h_adj = build_adj(n, h_edges)
        g_h = compute_girth(n, h_adj)
        assert g_h == w["girth_H"] and g_h >= w["g_req"], f"Girth mismatch on {w['family']}: {g_h} vs {w['girth_H']}"
        assert is_3_edge_connected(n, h_edges), f"Not 3EC on {w['family']}"
        c8 = count_cycles_exact(n, adj, 8)
        c16 = count_cycles_exact(n, adj, 16)
        assert c8 == w["c8"] and c16 == w["c16"], (
            f"Count mismatch on {w['family']}: Py ({c8},{c16}) vs C++ ({w['c8']},{w['c16']})"
        )
        if c8 == 0 and c16 == 0:
            print(f"  [ALERT! SIMULTANEOUS C8=0 AND C16=0 VERIFIED] {w['family']} n={n} g={g_h}")
        checked_a1 += 1

    # Verify top 12 sharpest Attack 2 C8=0 candidates
    a2 = [w for w in data.get("attack2_best_per_family", []) if w["c8"] == 0 and w["d_odd"] > 0]
    a2.sort(key=lambda x: (x["odd_margin"], x["n"]))
    checked_a2 = 0
    for w in a2[:12]:
        n = w["n"]
        edges = w["edges"]
        adj = build_adj(n, edges)
        h_edges = edges + [[0, 1]]
        h_adj = build_adj(n, h_edges)
        assert compute_girth(n, h_adj) >= 5, f"A2 girth < 5 on {w['family']}"
        assert is_3_edge_connected(n, h_edges), f"A2 not 3EC on {w['family']}"
        c8 = count_cycles_exact(n, adj, 8)
        assert c8 == 0, f"A2 C8 != 0 on {w['family']}: {c8}"
        checked_a2 += 1

    print("\n=== TOP 15 SHARPEST C8=0 EXTREMIZERS (BY C16) ===")
    c8z = [w for w in a1 if w["c8"] == 0]
    for w in c8z[:15]:
        print(f"  {w['family']:22s} cat={w['category']:18s} n={w['n']:2d} g={w['girth_H']} C8=0 C16={w['c16']:4d} "
              f"C32={w['c32_flag']:2d} C64={w['c64_flag']:2d} lam2={w['lambda2']:.3f} R={w['is_ramanujan']} "
              f"min2k={w['smallest_surviving_pow2']} run={w['longest_consec_run']} gap={w['cyc_max_gap_ratio']:.3f}")

    print("\n=== TOP 12 SHARPEST ATTACK 2 C8=0 ODD-OCTAVE EXTREMIZERS ===")
    for w in a2[:12]:
        print(f"  {w['family']:20s} topo={w['topo']:17s} n={w['n']:2d} C8=0 C16={w['c16']:4d} s2c={w['has_s2c']} "
              f"dmin={w['d_min']:2d} dodd={w['d_odd']:2d} odd_iv={w['odd_iv']} odd_m={w['odd_margin']:4d} "
              f"ok={w['odd_ok']} exact={w['spec_exact']}")

    print(f"\n[AUDIT PASS] Independently verified {checked_a1} Attack 1 extremizers and {checked_a2} Attack 2 C8=0 extremizers.")


if __name__ == "__main__":
    main()
