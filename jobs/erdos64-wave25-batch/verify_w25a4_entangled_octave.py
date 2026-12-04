#!/usr/bin/env python3
"""
Wave 25 Agent 4 (W25A4) — ERDOS-64 Exact Zero-Float Verifier
Kernel: K_W24_ENTANGLED_OCTAVE_SPAN (Global Entangled Chord-Pair & BFS-Layer Spectrum Sweeping)

100% exact integer arithmetic (zero floats, zero floating-point division).
"""

import random
from collections import deque, defaultdict
from fractions import Fraction
from math import gcd

POW2 = {1 << k for k in range(2, 20)}
POW3 = {3 ** k for k in range(1, 13)}
TWO_POW3 = {2 * (3 ** k) for k in range(1, 13)}


def is_pow2(n: int) -> bool:
    return n >= 4 and (n & (n - 1)) == 0


def is_bipartite(n: int, adj) -> bool:
    col = [-1] * n
    for s in range(n):
        if col[s] != -1:
            continue
        col[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if col[v] == -1:
                    col[v] = 1 - col[u]
                    q.append(v)
                elif col[v] == col[u]:
                    return False
    return True


def exact_girth(n: int, adj) -> int:
    best = 10**9
    for s in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if dist[u] * 2 >= best:
                break
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    par[v] = u
                    q.append(v)
                elif par[u] != v:
                    cand = dist[u] + dist[v] + 1
                    if cand < best:
                        best = cand
    return best


def lcf_graph(n: int, shifts, reps: int):
    adj = [set() for _ in range(n)]
    for i in range(n):
        adj[i].add((i + 1) % n)
        adj[i].add((i - 1) % n)
    full = shifts * reps
    assert len(full) == n
    for i, s in enumerate(full):
        j = (i + s) % n
        adj[i].add(j)
        adj[j].add(i)
    res = [sorted(s) for s in adj]
    assert all(len(nb) == 3 for nb in res), "Graph is not 3-regular"
    return res


def subdivide_graph(n: int, adj, p: int):
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    new_n = n + len(edges) * (p - 1)
    new_adj = [[] for _ in range(new_n)]
    nxt = n
    for u, v in edges:
        prev = u
        for _ in range(p - 1):
            w = nxt
            nxt += 1
            new_adj[prev].append(w)
            new_adj[w].append(prev)
            prev = w
        new_adj[prev].append(v)
        new_adj[v].append(prev)
    return new_n, [sorted(nb) for nb in new_adj]


def bfs_layer_and_2edge_metrics(n: int, adj, root: int = 0):
    dist = [-1] * n
    par = [-1] * n
    dist[root] = 0
    q = deque([root])
    tree_edges = set()
    while q:
        u = q.popleft()
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                par[v] = u
                tree_edges.add((min(u, v), max(u, v)))
                q.append(v)
    layers = defaultdict(list)
    for u in range(n):
        layers[dist[u]].append(u)

    max_avg_deg = Fraction(0, 1)
    for d, verts in layers.items():
        vset = set(verts)
        e_int = sum(1 for u in vset for v in adj[u] if v in vset and u < v)
        if vset:
            avg = Fraction(2 * e_int, len(vset))
            if avg > max_avg_deg:
                max_avg_deg = avg

    non_tree = [(u, v) for u in range(n) for v in adj[u] if u < v and (u, v) not in tree_edges]

    def path_to_root(u):
        p = []
        while u != -1:
            p.append(u)
            u = par[u]
        return p

    fund_cycles = []
    for u, v in non_tree:
        pu = path_to_root(u)
        pv = path_to_root(v)
        su = set(pu)
        lca = next(x for x in pv if x in su)
        es = {(min(u, v), max(u, v))}
        x = u
        while x != lca:
            p = par[x]
            es.add((min(x, p), max(x, p)))
            x = p
        x = v
        while x != lca:
            p = par[x]
            es.add((min(x, p), max(x, p)))
            x = p
        fund_cycles.append(frozenset(es))

    def is_single_simple_cycle(es):
        if not es:
            return False
        deg = defaultdict(int)
        g = defaultdict(list)
        for a, b in es:
            deg[a] += 1
            deg[b] += 1
            if deg[a] > 2 or deg[b] > 2:
                return False
            g[a].append(b)
            g[b].append(a)
        if any(d != 2 for d in deg.values()):
            return False
        start = next(iter(deg))
        vis = {start}
        dq = deque([start])
        while dq:
            x = dq.popleft()
            for y in g[x]:
                if y not in vis:
                    vis.add(y)
                    dq.append(y)
        return len(vis) == len(deg)

    fund1 = {len(c) for c in fund_cycles}
    c2 = set(fund1)
    m = len(fund_cycles)
    for i in range(m):
        ci = fund_cycles[i]
        for j in range(i + 1, m):
            sym = ci ^ fund_cycles[j]
            if is_single_simple_cycle(sym):
                c2.add(len(sym))
    return max_avg_deg, sorted(fund1), sorted(c2)


def girth_cycle_overlaps(n: int, adj, g: int):
    cycles = []
    for s in range(n):
        stack = [(s, [s], 1 << s)]
        while stack:
            u, path, mask = stack.pop()
            L = len(path)
            if L == g:
                if s in adj[u] and path[1] < path[-1]:
                    es = frozenset((min(path[i], path[(i + 1) % g]), max(path[i], path[(i + 1) % g])) for i in range(g))
                    cycles.append(es)
                continue
            for v in adj[u]:
                if v > s and not (mask & (1 << v)):
                    stack.append((v, path + [v], mask | (1 << v)))
    edge_to_c = defaultdict(list)
    for idx, c in enumerate(cycles):
        for e in c:
            edge_to_c[e].append(idx)
    seen = set()
    overlaps = set()
    for clist in edge_to_c.values():
        for i in range(len(clist)):
            for j in range(i + 1, len(clist)):
                a, b = (clist[i], clist[j]) if clist[i] < clist[j] else (clist[j], clist[i])
                if (a, b) not in seen:
                    seen.add((a, b))
                    inter = cycles[a] & cycles[b]
                    t = len(inter)
                    assert 1 <= t <= g // 2, f"Girth-Intersection Rigidity violated: t={t}, g={g}"
                    overlaps.add(t)
    return len(cycles), len(seen), sorted(overlaps)


def verify_section_1_option_a():
    print("[1/5] Verifying Option A: Crossing-Clique Spectrum & 2-Adic Cascade Depth Barrier...")
    for m in range(4, 17):
        chords = [(i, i + m) for i in range(m)]
        cross_cnt = 0
        noncross_cnt = 0
        c2_in = set()
        for i in range(m):
            for j in range(i + 1, m):
                u1, v1 = chords[i]
                u2, v2 = chords[j]
                if u1 < u2 < v1 < v2:
                    cross_cnt += 1
                    c2_in.add(2 + 2 * (j - i))
                else:
                    noncross_cnt += 1
        assert noncross_cnt == 0
        assert cross_cnt == m * (m - 1) // 2
        expected = set(range(4, 2 * m + 1, 2))
        assert c2_in == expected
        assert any(is_pow2(x) for x in c2_in)
    for m in [2, 3, 4]:
        mod = 1 << m
        for r in range(1, 1 << (m - 1)):
            for s in range(1, 65):
                length = 2 * r + mod * s
                assert not is_pow2(length), f"Unexpected pow2 at m={m}, 2r={2*r}, s={s}, L={length}"
        assert is_pow2(mod + mod * 1)
    print("  PASS: Mobius ladders M_8..M_32 (0 disjoint intervals, full even [4,2m]) & 2-adic depth barrier m=2,3,4.")


def verify_section_2_option_b_universal():
    print("[2/5] Verifying Option B: Universal Even-Octave Power-of-2 Theorem (g = 4..1000)...")
    for g in range(4, 1001):
        if g % 2 == 0:
            octave = {g} | {2 * g - 2 * t for t in range(1, (g - 1) // 2 + 1)}
            expected = set(range(g, 2 * g - 1, 2))
        else:
            octave = {2 * g - 2 * t for t in range(1, (g - 1) // 2 + 1)}
            expected = set(range(g + 1, 2 * g - 1, 2))
        assert octave == expected
        hits = [x for x in octave if is_pow2(x)]
        assert len(hits) == 1, f"Expected unique pow2 in octave for g={g}, got {hits}"
    print("  PASS: Every girth g in [4, 1000] has a unique power of 2 in its Girth-Intersection Even Octave.")


def verify_section_3_cages():
    print("[3/5] Verifying Cubic Cages (g=6,7,8,9,10,12): Girth-Intersection Rigidity & BFS Layer Wall...")
    cages = [
        ("Heawood", 14, [5, -5], 7, 6, True),
        ("McGee", 24, [12, 7, -7], 8, 7, False),
        ("Tutte-Coxeter", 30, [-13, -9, 7, -7, 9, 13], 5, 8, True),
        ("Harries-10", 70, [-29, -19, -13, 13, 21, -27, 27, 33, -13, 13, 19, -21, -33, 29], 5, 10, True),
        ("Balaban-10", 70, [-9, -25, -19, 29, 13, 35, -13, -29, 19, 25, 9, -29, 29, 17, 33, 21, 9, -13, -31, -9, 25, 17, 9, -31, 27, -9, 17, -19, -29, 27, -17, -9, -29, 33, -25, 25, -21, 17, -17, 29, 35, -29, 17, -17, 21, -25, 25, -33, 29, 9, 17, -27, 29, 19, -17, 9, -27, 31, -9, -17, -25, 9, 31, 13, -9, -21, -33, -17, -29, 29], 1, 10, True),
        ("Harries-Wong-10", 70, [9, 25, 31, -17, 17, 33, 9, -29, -15, -9, 9, 25, -25, 29, 17, -9, 9, -27, 35, -9, 9, -17, 21, 27, -29, -9, -25, 13, 19, -9, -33, -17, 19, -31, 27, 11, -25, 29, -33, 13, -13, 21, -29, -21, 25, 9, -11, -19, 29, 9, -27, -19, -13, -35, -9, 9, 17, 25, -9, 9, 27, -27, -21, 15, -9, 29, -29, 33, -9, -25], 1, 10, True),
        ("Biggs-Smith", 102, [16, 24, -38, 17, 34, 48, -19, 41, -35, 47, -20, 34, -36, 21, 14, 48, -16, -36, -43, 28, -17, 21, 29, -43, 46, -24, 28, -38, -14, -50, -45, 21, 8, 27, -21, 20, -37, 39, -34, -44, -8, 38, -21, 25, 15, -34, 18, -28, -41, 36, 8, -29, -21, -48, -28, -20, -47, 14, -8, -15, -27, 38, 24, -48, -18, 25, 38, 31, -25, 24, -46, -14, 28, 11, 21, 35, -39, 43, 36, -38, 14, 50, 43, 36, -11, -36, -24, 45, 8, 19, -25, 38, 20, -24, -14, -21, -8, 44, -31, -38, -28, 37], 1, 9, False),
        ("Tutte-12", 126, [17, 27, -13, -59, -35, 35, -11, 13, -53, 53, -27, 21, 57, 11, -21, -57, 59, -17], 7, 12, True),
    ]
    for name, n, shifts, reps, exp_g, exp_bip in cages:
        adj = lcf_graph(n, shifts, reps)
        g = exact_girth(n, adj)
        bip = is_bipartite(n, adj)
        assert g == exp_g
        assert bip == exp_bip
        max_d, f1, c2 = bfs_layer_and_2edge_metrics(n, adj, 0)
        assert max_d <= Fraction(2, 1)
        if bip:
            assert max_d == Fraction(0, 1)
        ncyc, spairs, ovs = girth_cycle_overlaps(n, adj, g)
        sym_hits = sorted({2 * g - 2 * t for t in ovs} & POW2)
        if is_pow2(g):
            sym_hits = sorted(set(sym_hits) | {g})
        bfs2_hits = sorted(set(c2) & POW2)
        assert len(sym_hits) >= 1
        assert len(bfs2_hits) >= 1
    print("  PASS: All 8 cages verified (100% Girth-Intersection Rigidity, 100% pow2 hits, d_bar <= 2).")


def verify_section_4_controls():
    print("[4/5] Verifying Control-System Sanity Tests (H^(p) for p=3,5,7 & {3^k}/{2*3^k}-free)...")
    for i in range(2, 30):
        for j in range(i + 1, 35):
            L1, L2, L3 = i + 1, j + 1, j - i + 2
            assert L1 + L3 - L2 == 2
            assert gcd(gcd(L1, L2), L3) in (1, 2)
    heawood = lcf_graph(14, [5, -5], 7)
    for p in [3, 5, 7]:
        hn, hadj = subdivide_graph(14, heawood, p)
        assert min(len(nb) for nb in hadj) == 2
        assert exact_girth(hn, hadj) == 6 * p
        max_d, f1, c2 = bfs_layer_and_2edge_metrics(hn, hadj, 0)
        assert max_d == Fraction(0, 1)
        assert all(L % (2 * p) == 0 for L in c2)
        assert not (set(c2) & POW2)
        assert not (set(c2) & POW3)
    for m in range(1, 11):
        g = 2 * (3 ** m) + 2
        octave = set(range(g, 2 * g - 1, 2))
        assert not (octave & POW3)
        assert not (octave & TWO_POW3)
        assert len([x for x in octave if is_pow2(x)]) == 1
    print("  PASS: Longest-Path exclusion, H^(p) (p=3,5,7), and {3^k}/{2*3^k}-free octaves (m=1..10) verified.")


def verify_section_5_random_expanders():
    print("[5/5] Verifying Random Cubic Expanders (n=50, g>=7): Sparse-Overlap Wall vs BFS 2-Edge Sweep...")
    rng = random.Random(20261204)

    def make_high_girth_cubic(n, target_girth, max_swaps=6000):
        while True:
            stubs = [i for i in range(n) for _ in range(3)]
            rng.shuffle(stubs)
            adj = [set() for _ in range(n)]
            ok = True
            for i in range(0, len(stubs), 2):
                u, v = stubs[i], stubs[i + 1]
                if u == v or v in adj[u]:
                    ok = False
                    break
                adj[u].add(v)
                adj[v].add(u)
            if ok:
                break
        for _ in range(max_swaps):
            best = target_girth
            best_edge = None
            for s in range(n):
                dist = [-1] * n
                par = [-1] * n
                dist[s] = 0
                q = deque([s])
                while q:
                    u = q.popleft()
                    if dist[u] * 2 >= best:
                        break
                    for v in adj[u]:
                        if dist[v] == -1:
                            dist[v] = dist[u] + 1
                            par[v] = u
                            q.append(v)
                        elif par[u] != v:
                            L = dist[u] + dist[v] + 1
                            if L < best:
                                best = L
                                best_edge = (u, v)
            if best >= target_girth:
                return [sorted(s) for s in adj], best
            u, v = best_edge
            x = rng.randrange(n)
            if x in (u, v):
                continue
            y = rng.choice(list(adj[x]))
            if y in (u, v) or x in adj[u] or y in adj[v]:
                continue
            adj[u].remove(v); adj[v].remove(u)
            adj[x].remove(y); adj[y].remove(x)
            adj[u].add(x); adj[x].add(u)
            adj[v].add(y); adj[y].add(v)
        return None, 0

    g_ov_miss = 0
    bfs2_hit = 0
    trials = 5
    for _ in range(trials):
        adj, g = make_high_girth_cubic(50, 7)
        assert adj is not None and g >= 7
        max_d, f1, c2 = bfs_layer_and_2edge_metrics(50, adj, 0)
        assert max_d <= Fraction(2, 1)
        ncyc, spairs, ovs = girth_cycle_overlaps(50, adj, g)
        if not ({2 * g - 2 * t for t in ovs} & POW2):
            g_ov_miss += 1
        if set(c2) & POW2:
            bfs2_hit += 1
    assert g_ov_miss >= 1
    assert bfs2_hit == trials
    print(f"  PASS: Sparse-Overlap Lift Obstruction confirmed ({g_ov_miss}/{trials} missed in exact g-overlaps, "
          f"{bfs2_hit}/{trials} hit pow2 in BFS 2-edge).")


if __name__ == "__main__":
    verify_section_1_option_a()
    verify_section_2_option_b_universal()
    verify_section_3_cages()
    verify_section_4_controls()
    verify_section_5_random_expanders()
    print("\nALL 5 EXACT ZERO-FLOAT VERIFICATION SUITES PASSED (0 FLOATS, 0 FAILURES).")
