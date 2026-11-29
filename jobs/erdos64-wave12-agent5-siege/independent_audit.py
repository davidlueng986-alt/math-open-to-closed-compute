#!/usr/bin/env python3
"""
Wave 12 Agent 5 — Independent Zero-Shared-Code Audit Script:
1. Verifies relaxed SAT witnesses for Frontier (b) g>=7 (n=34, n=36) and Frontier (a) g>=5 (n=26):
   checks vertex count, simple graph, exact Near2 degree sequence (deg(0)=deg(w)=2, others 3, (0,w) not edge),
   exact girth via BFS, and presence of a 2^k-cycle.
2. Independent brute-force enumeration of ALL 4-port blocks on n=6 (no C++ code shared)
   to cross-check Frontier (c) alternating chain Stage 1 & Stage 2 UNSAT for (6, 6).
"""
import itertools
from collections import deque

def verify_near2_witness(name, n, w, edges, min_girth):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        assert v not in adj[u], f"Duplicate edge ({u},{v})"
        adj[u].add(v)
        adj[v].add(u)
    assert w not in adj[0], "(0, w) must not be an edge"
    for v in range(n):
        exp = 2 if v in (0, w) else 3
        assert len(adj[v]) == exp, f"deg({v})={len(adj[v])} != {exp}"

    girth = 10**9
    for s in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for nb in adj[u]:
                if dist[nb] == -1:
                    dist[nb] = dist[u] + 1
                    parent[nb] = u
                    q.append(nb)
                elif parent[u] != nb:
                    girth = min(girth, dist[u] + dist[nb] + 1)
    assert girth >= min_girth, f"{name}: girth={girth} < {min_girth}"

    found_pow2 = None
    for L in (4, 8, 16, 32):
        if L > n:
            break
        def dfs(start, cur, depth, vis):
            if depth == L - 1:
                return start in adj[cur]
            for nb in adj[cur]:
                if nb > start and not (vis & (1 << nb)):
                    if dfs(start, nb, depth + 1, vis | (1 << nb)):
                        return True
            return False
        for s in range(n):
            for nb in adj[s]:
                if nb > s:
                    if dfs(s, nb, 1, (1 << s) | (1 << nb)):
                        found_pow2 = L
                        break
            if found_pow2:
                break
        if found_pow2:
            break
    print(f"[AUDIT PASS] {name}: n={n}, w={w}, |E|={len(edges)}, exact_girth={girth} (>={min_girth}), deg_ok=True, witness_pow2_cycle=C_{found_pow2}")

def audit_n6_alternating_bruteforce():
    n = 6
    all_edges = [(u, v) for u in range(n) for v in range(u + 1, n)]
    valid_blocks = []
    for comb in itertools.combinations(all_edges, 7):
        deg = [0] * n
        adj = [0] * n
        for u, v in comb:
            deg[u] += 1; deg[v] += 1
            adj[u] |= 1 << v; adj[v] |= 1 << u
        if deg != [2, 2, 2, 2, 3, 3]:
            continue
        has_c4 = False
        for u in range(n):
            for v in range(u + 1, n):
                if bin(adj[u] & adj[v]).count("1") >= 2:
                    has_c4 = True
                    break
            if has_c4:
                break
        if not has_c4:
            valid_blocks.append(adj)
    survivors = 0
    for b1 in valid_blocks:
        for b2 in valid_blocks:
            radj = [set() for _ in range(12)]
            for u in range(6):
                for v in range(6):
                    if b1[u] & (1 << v): radj[u].add(v)
                    if b2[u] & (1 << v): radj[6 + u].add(6 + v)
            for a, b in [(2, 6), (3, 7), (8, 0), (9, 1)]:
                radj[a].add(b); radj[b].add(a)
            has_p2 = False
            for L in (4, 8):
                def dfs(s, c, d, vis):
                    if d == L - 1:
                        return s in radj[c]
                    for nb in radj[c]:
                        if nb > s and not (vis & (1 << nb)):
                            if dfs(s, nb, d + 1, vis | (1 << nb)):
                                return True
                    return False
                for s in range(12):
                    for nb in radj[s]:
                        if nb > s and dfs(s, nb, 1, (1 << s) | (1 << nb)):
                            has_p2 = True
                            break
                    if has_p2:
                        break
                if has_p2:
                    break
            if not has_p2:
                survivors += 1
    assert survivors == 0, f"Unexpected survivor in brute-force (6,6): {survivors}"
    print(f"[AUDIT PASS] Independent brute-force n=6 4-port blocks: total_labeled_C4_free={len(valid_blocks)}, (6,6) alternating ring C4/C8-free survivors=0 (UNSAT confirmed!)")

if __name__ == "__main__":
    verify_near2_witness(
        "FrontierB_g7_n34_relax", 34, 3,
        [(0,1),(0,2),(1,3),(1,4),(2,5),(2,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,12),(6,13),
         (7,10),(7,14),(8,11),(8,15),(9,13),(9,16),(10,16),(11,17),(12,18),(12,19),(13,20),
         (14,18),(14,21),(15,22),(15,23),(16,24),(17,25),(17,26),(18,27),(19,22),(19,25),
         (20,23),(20,28),(21,28),(21,29),(22,30),(23,31),(24,29),(24,30),(25,32),(26,28),
         (26,33),(27,31),(27,33),(29,32),(30,33),(31,32)], 7)
    verify_near2_witness(
        "FrontierB_g7_n36_relax", 36, 3,
        [(0,1),(0,2),(1,3),(1,4),(2,5),(2,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,12),(6,13),
         (7,10),(7,14),(8,11),(8,15),(9,13),(9,16),(10,16),(11,17),(12,14),(12,18),(13,19),
         (14,20),(15,21),(15,22),(16,23),(17,24),(17,25),(18,21),(18,26),(19,24),(19,27),
         (20,28),(20,29),(21,30),(22,27),(22,28),(23,31),(23,32),(24,33),(25,26),(25,29),
         (26,31),(27,32),(28,34),(29,35),(30,33),(30,35),(31,34),(32,35),(33,34)], 7)
    verify_near2_witness(
        "FrontierA_g5_n26_relax", 26, 3,
        [(0,1),(0,2),(1,3),(1,4),(2,5),(2,6),(3,5),(4,6),(4,7),(5,7),(6,8),(7,9),(8,9),
         (8,10),(9,11),(10,12),(10,13),(11,12),(11,14),(12,15),(13,14),(13,16),(14,17),
         (15,16),(15,18),(16,19),(17,20),(17,21),(18,22),(18,23),(19,24),(19,25),(20,22),
         (20,24),(21,23),(21,25),(22,25),(23,24)], 5)
    audit_n6_alternating_bruteforce()
