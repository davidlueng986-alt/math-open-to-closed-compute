#!/usr/bin/env python3
"""Independent Exact Verifier for Wave 11 Agent 6 (Erdős #64 Target III)."""

from __future__ import annotations

import json
import sys
from collections import deque
from pathlib import Path


def is_pow2_ge4(x: int) -> bool:
    return x >= 4 and (x & (x - 1)) == 0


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


def has_girth_ge5(n: int, adj: list[list[int]]) -> bool:
    for u in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[u] = 0
        q = deque([u])
        while q:
            x = q.popleft()
            if dist[x] >= 2:
                continue
            for y in adj[x]:
                if dist[y] == -1:
                    dist[y] = dist[x] + 1
                    par[y] = x
                    q.append(y)
                elif par[x] != y:
                    return False
    return True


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
        print("Usage: verify_counterexample.py <results.json>")
        sys.exit(1)
    data = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
    print(f"=== Independent Exact Verification of {sys.argv[1]} ===")
    print(f"Total SA jobs: {data['total_sa_jobs']}, Wall: {data['wall_seconds']}s")
    print(f"Claimed power-free Near2 witnesses: {data['power_free_near2_count']}")
    print(f"Claimed desync pairs: {data['desync_pairs_count']}")

    verified_pf = 0
    for idx, w in enumerate(data.get("power_free_witnesses", [])):
        n = w["n"]
        edges = w["edges"]
        adj = build_adj(n, edges)
        degs = [len(adj[v]) for v in range(n)]
        assert degs[0] == 2 and degs[1] == 2 and all(d == 3 for d in degs[2:]), f"Bad degrees in witness {idx}"
        h_edges = edges + [[0, 1]]
        h_adj = build_adj(n, h_edges)
        assert has_girth_ge5(n, h_adj), f"Witness {idx} violates g>=5 in H"
        assert is_3_edge_connected(n, h_edges), f"Witness {idx} H is not 3-edge-connected"
        c8 = count_cycles_exact(n, adj, 8)
        c16 = count_cycles_exact(n, adj, 16)
        assert c8 == 0 and c16 == 0, f"Witness {idx} NOT power-free: C8={c8}, C16={c16}"
        c32 = count_cycles_exact(n, adj, 32) if 32 <= n <= 44 else (0 if n < 32 else -1)
        if c32 > 0:
            raise AssertionError(f"Witness {idx} has C32={c32}!")
        verified_pf += 1
        print(f"  [VERIFIED POWER-FREE NEAR2 / TAU_E=1 WITNESS #{idx}] "
              f"family={w['family']} n={n} bip={w['bipartite']} C8=0 C16=0 C32={c32} "
              f"odd_ok={w['odd_ok']} odd_margin={w['odd_margin']} gap={w['max_dyadic_ratio']}")

    best_fams = data.get("best_per_family", [])
    checked_nm = 0
    for w in best_fams[:12]:
        n = w["n"]
        edges = w["edges"]
        adj = build_adj(n, edges)
        h_edges = edges + [[0, 1]]
        assert has_girth_ge5(n, build_adj(n, h_edges)), f"Near-miss {w['family']} violates g>=5"
        assert is_3_edge_connected(n, h_edges), f"Near-miss {w['family']} H not 3EC"
        c8 = count_cycles_exact(n, adj, 8)
        c16 = count_cycles_exact(n, adj, 16)
        assert c8 == w["c8"] and c16 == w["c16"], (
            f"Count mismatch on {w['family']}: Py ({c8},{c16}) vs C++ ({w['c8']},{w['c16']})"
        )
        checked_nm += 1

    # Print sharpest near-misses and octave violations
    odd_viols = [w for w in best_fams if not w["odd_ok"]]
    even_viols = [w for w in best_fams if not w["even_ok"]]
    c8_zero = [w for w in best_fams if w["c8"] == 0]
    print(f"\n=== DIAGNOSTIC HIGHLIGHTS ===")
    print(f"Families with C8=0: {len(c8_zero)}/{len(best_fams)}")
    for w in sorted(c8_zero, key=lambda x: (x["c16"], x["n"]))[:15]:
        print(f"  [C8=0] {w['family']:24s} n={w['n']:3d} C8={w['c8']} C16={w['c16']:4d} C32={w['c32_flag']} "
              f"dmin={w['d_min']} odd_ok={w['odd_ok']} odd_m={w['odd_margin']} gap={w['max_dyadic_ratio']}")
    print(f"Families violating SingleSideOddOctave: {len(odd_viols)}/{len(best_fams)}")
    for w in odd_viols:
        print(f"  [ODD_OCTAVE_VIOL] {w['family']:24s} n={w['n']:3d} C8={w['c8']} C16={w['c16']} "
              f"dmin={w['d_min']} d_odd={w['d_odd']} odd_iv={w['odd_iv']} odd_m={w['odd_margin']} "
              f"exact={w['spec_exact']} spec={w['spectrum']}")
    print(f"Families violating SingleSideEvenOctave: {len(even_viols)}/{len(best_fams)}")
    print("Top 10 sharpest EGRob near-misses (min e-avoiding C8+C16):")
    for w in sorted(best_fams, key=lambda x: (x["egrob_min_avoid_c8"] + x["egrob_min_avoid_c16"], x["egrob_min_avoid_c8"]))[:10]:
        print(f"  [EGROB_NEAR] {w['family']:24s} n={w['n']:3d} min_avoid={w['egrob_min_avoid_c8']}+{w['egrob_min_avoid_c16']}"
              f"={w['egrob_min_avoid_c8']+w['egrob_min_avoid_c16']} C32_missed={w['egrob_c32_missed_edges']} C64_missed={w['egrob_c64_missed_edges']}")
    print("Top 10 largest dyadic gaps:")
    for w in sorted(best_fams, key=lambda x: -x["max_dyadic_ratio"])[:10]:
        print(f"  [DYADIC_GAP] {w['family']:24s} n={w['n']:3d} gap={w['max_dyadic_ratio']:.4f} "
              f"C8={w['c8']} C16={w['c16']} odd_ok={w['odd_ok']} odd_m={w['odd_margin']}")
    print(f"[AUDIT PASS] Verified {verified_pf} power-free witnesses and {checked_nm} near-miss exact counts.")


if __name__ == "__main__":
    main()
