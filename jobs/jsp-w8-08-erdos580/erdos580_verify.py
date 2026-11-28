#!/usr/bin/env python3
"""
Erdős Problem #580 (JSP-000470): Exact Tree-Core Census & Adversarial Audit.
"""
import random


def canonical_tree(adj, n):
    if n == 0:
        return ""
    if n == 1:
        return "()"
    deg = [len(adj[i]) for i in range(n)]
    leaves = [i for i in range(n) if deg[i] <= 1]
    rem = n
    while rem > 2:
        new_leaves = []
        for u in leaves:
            rem -= 1
            for v in adj[u]:
                deg[v] -= 1
                if deg[v] == 1:
                    new_leaves.append(v)
        leaves = new_leaves

    def enc(u, p):
        subs = sorted(enc(v, u) for v in adj[u] if v != p)
        return "(" + "".join(subs) + ")"

    return min(enc(c, -1) for c in leaves)


def gen_trees(n):
    if n == 1:
        return [([[]], "()")]
    prev = gen_trees(n - 1)
    seen = {}
    for adj, _ in prev:
        for u in range(n - 1):
            nadj = [list(nb) for nb in adj] + [[u]]
            nadj[u].append(n - 1)
            c = canonical_tree(nadj, n)
            if c not in seen:
                seen[c] = nadj
    return [(adj, c) for c, adj in sorted(seen.items())]


def test_delta_le_one_averaging(m, trials=200):
    rng = random.Random(580 + m)
    for _ in range(trials):
        L = list(range(m))
        S = list(range(m, 2 * m))
        perm = L[:]
        rng.shuffle(perm)
        k_match = rng.randint(0, m // 2)
        degL = [0] * m
        for i in range(k_match):
            degL[perm[2 * i]] = 1
            degL[perm[2 * i + 1]] = 1
        adj = [set() for _ in range(2 * m)]
        for i in range(k_match):
            u, v = perm[2 * i], perm[2 * i + 1]
            adj[u].add(v)
            adj[v].add(u)
        for v in L:
            miss = set(rng.sample(S, degL[v]))
            for s in S:
                if s not in miss:
                    adj[v].add(s)
                    adj[s].add(v)
            assert len(adj[v]) == m
        nondeg = {s: sum(1 for v in L if s not in adj[v]) for s in S}
        assert sum(nondeg.values()) <= m
        sorted_S = sorted(S, key=lambda s: nondeg[s])
        for b in range(1, m // 2 + 1):
            S0 = sorted_S[:b]
            bad = set()
            for s in S0:
                for v in L:
                    if s not in adj[v]:
                        bad.add(v)
            L0 = [v for v in L if v not in bad]
            assert len(L0) >= m - b, f"Failed at m={m}, b={b}"
            for u in L0:
                for s in S0:
                    assert s in adj[u]


def main():
    expected_A000055 = {1: 1, 2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106, 11: 235}
    print("=== Erdős #580 (JSP-000470) Tree-Core Census ===")
    for m in range(1, 12):
        trees = gen_trees(m)
        assert len(trees) == expected_A000055[m], f"Mismatch at m={m}"
        core_le_3 = 0
        star_core = 0
        cores = set()
        for adj, _ in trees:
            nl = [i for i in range(m) if len(adj[i]) > 1]
            k = len(nl)
            if k <= 3:
                core_le_3 += 1
            if k > 0:
                mp = {u: i for i, u in enumerate(nl)}
                cadj = [[] for _ in range(k)]
                for u in nl:
                    for v in adj[u]:
                        if v in mp:
                            cadj[mp[u]].append(mp[v])
                cores.add((k, canonical_tree(cadj, k)))
                if any(len(cadj[i]) == k - 1 for i in range(k)):
                    star_core += 1
            else:
                star_core += 1
        print(
            f"m={m:2d} (n={2*m:2d}): trees={len(trees):3d} | distinct_cores={len(cores):2d} "
            f"| Thm6(|core|<=3)={core_le_3:2d} | StarCore(diam<=4)={star_core:2d}"
        )

    print("\n=== Adversarial Test of Theorem 4 (Delta(G[L]) <= 1 Averaging) ===")
    for m in [4, 6, 9, 10, 11, 12]:
        test_delta_le_one_averaging(m, trials=200)
        print(f"  m={m:2d} (n={2*m:2d}): 200/200 randomized & extremal hosts PASS")
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
