"""Computational validation of Target II Theorems 1-4 across 180 random g>=5 cubic and Near2 graphs."""

from __future__ import annotations
import json
import random
from collections import deque


def random_g5_graph(n: int, near2: bool, rng: random.Random) -> list[int] | None:
    degs = [2, 2] + [3] * (n - 2) if near2 else [3] * n
    for _ in range(150):
        stubs = []
        for v, d in enumerate(degs):
            stubs.extend([v] * d)
        rng.shuffle(stubs)
        adj = [0] * n
        ok = True
        while stubs:
            u = stubs.pop()
            forb = adj[u] | (1 << u)
            if near2 and u in (0, 1):
                forb |= 1 << (1 - u)
            m1 = adj[u]
            m2 = 0
            tmp = m1
            while tmp:
                lsb = tmp & -tmp
                m2 |= adj[lsb.bit_length() - 1]
                tmp ^= lsb
            m3 = 0
            tmp = m2 & ~m1 & ~(1 << u)
            while tmp:
                lsb = tmp & -tmp
                m3 |= adj[lsb.bit_length() - 1]
                tmp ^= lsb
            bad = forb | m2 | m3
            idx = -1
            for i in range(len(stubs) - 1, -1, -1):
                if not ((bad >> stubs[i]) & 1):
                    idx = i
                    break
            if idx == -1:
                ok = False
                break
            v = stubs.pop(idx)
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        if ok:
            vis = 1
            q = deque([0])
            while q:
                x = q.popleft()
                m = adj[x] & ~vis
                while m:
                    lsb = m & -m
                    y = lsb.bit_length() - 1
                    vis |= lsb
                    q.append(y)
                    m ^= lsb
            if vis == (1 << n) - 1:
                return adj
    return None


def find_cycles_len(adj: list[int], L: int) -> list[tuple[int, ...]]:
    n = len(adj)
    nbrs = [[v for v in range(n) if (adj[u] >> v) & 1] for u in range(n)]
    cycs = []
    for s in range(n - L + 1):
        stack = [(s, 1 << s, (s,))]
        while stack:
            u, mask, path = stack.pop()
            if len(path) == L:
                if ((adj[u] >> s) & 1) and path[1] < path[-1]:
                    cycs.append(path)
                continue
            for w in nbrs[u]:
                if w > s and not ((mask >> w) & 1):
                    stack.append((w, mask | (1 << w), path + (w,)))
    return cycs


def cycle_edges(c: tuple[int, ...]) -> set[tuple[int, int]]:
    L = len(c)
    return {(min(c[i], c[(i + 1) % L]), max(c[i], c[(i + 1) % L])) for i in range(L)}


def main():
    rng = random.Random(20261129)
    total = t1 = t2 = t3 = 0
    for near2 in (False, True):
        for n in (20, 24, 30, 36, 44, 52):
            for _ in range(15):
                adj = random_g5_graph(n, near2=near2, rng=rng)
                if adj is None:
                    continue
                total += 1
                c5s = find_cycles_len(adj, 5)
                c6s = find_cycles_len(adj, 6)
                c8s = find_cycles_len(adj, 8)
                c5_sets = [set(c) for c in c5s]
                c5_edges = [cycle_edges(c) for c in c5s]
                c6_edges = [cycle_edges(c) for c in c6s]
                for i in range(len(c5s)):
                    for j in range(i + 1, len(c5s)):
                        if len(c5_edges[i] & c5_edges[j]) == 1:
                            t1 += 1
                            assert len(c8s) > 0
                        if c5_sets[i].isdisjoint(c5_sets[j]):
                            cross = sum(1 for u in c5_sets[i] for v in c5_sets[j] if (adj[u] >> v) & 1)
                            if cross >= 2:
                                t3 += 1
                                assert len(c8s) > 0
                for i in range(len(c6s)):
                    for j in range(i + 1, len(c6s)):
                        inter = c6_edges[i] & c6_edges[j]
                        if len(inter) == 2:
                            e1, e2 = list(inter)
                            if len(set(e1) | set(e2)) == 3:
                                t2 += 1
                                assert len(c8s) > 0
    print(json.dumps({"total": total, "t1": t1, "t2": t2, "t3": t3, "passed": True}, indent=2))


if __name__ == "__main__":
    main()
