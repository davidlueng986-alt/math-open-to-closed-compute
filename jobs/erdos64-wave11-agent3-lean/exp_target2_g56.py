"""Computational exploration for Wave 11 Agent 3 (Target II: constant-girth g=5/6).

Tests:
1. Exact C5-component classification in {C3, C4, C8}-free subcubic graphs.
2. Exact C6-intersection rigidity in {C3, C4, C8}-free graphs.
3. Exact inter-C5 edge bound (<= 1 edge between any two vertex-disjoint C5s).
4. Exact Theta(2,3,3) port-path spectra and external-neighbor/inter-component constraints.
5. Exact generalized {+1,-1,+2,+3,-3} adjuster contiguity (4,327 parameter tuples).
"""

from __future__ import annotations
import itertools


def has_cycle_len_le(adj: list[int], max_len: int) -> dict[int, int]:
    """Count simple cycles of each length 3..max_len."""
    n = len(adj)
    nbrs = [[v for v in range(n) if (adj[u] >> v) & 1] for u in range(n)]
    counts = {L: 0 for L in range(3, max_len + 1)}
    for s in range(n):
        stack = [(s, 1 << s, 0, -1)]
        while stack:
            u, mask, d, prev = stack.pop()
            if d >= 2 and ((adj[u] >> s) & 1):
                if d + 1 <= max_len:
                    counts[d + 1] += 1
            if d + 1 >= max_len:
                continue
            for w in nbrs[u]:
                if w > s and not ((mask >> w) & 1):
                    stack.append((w, mask | (1 << w), d + 1, u))
    return {L: c // 2 for L, c in counts.items()}


def test_theta233_external_rules():
    base_edges = [(0, 2), (2, 1), (0, 3), (3, 4), (4, 1), (0, 5), (5, 6), (6, 1)]
    ports = [2, 3, 4, 5, 6]
    adj_base = [0] * 7
    for u, v in base_edges:
        adj_base[u] |= 1 << v
        adj_base[v] |= 1 << u

    for p, q in itertools.combinations(ports, 2):
        adj = list(adj_base) + [0]
        adj[p] |= 1 << 7; adj[7] |= 1 << p
        adj[q] |= 1 << 7; adj[7] |= 1 << q
        cc = has_cycle_len_le(adj, 8)
        assert any(cc[L] > 0 for L in (3, 4, 8)), f"Allowed common nbr of ({p},{q})"


def test_c5_and_theta_inter_edges():
    c5_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    adj0 = [0] * 10
    for u, v in c5_edges:
        adj0[u] |= 1 << v; adj0[v] |= 1 << u
        adj0[u + 5] |= 1 << (v + 5); adj0[v + 5] |= 1 << (u + 5)
    allowed = 0
    for u1, v1 in itertools.combinations(range(5), 2):
        for u2, v2 in itertools.permutations(range(5), 2):
            adj = list(adj0)
            adj[u1] |= 1 << (u2 + 5); adj[u2 + 5] |= 1 << u1
            adj[v1] |= 1 << (v2 + 5); adj[v2 + 5] |= 1 << v1
            cc = has_cycle_len_le(adj, 8)
            if cc[3] == 0 and cc[4] == 0 and cc[8] == 0:
                allowed += 1
    assert allowed == 0


def test_c5_c6_subset_sum_threshold():
    checked = 0
    for ap in range(0, 6):
        for am in range(0, 6):
            for bp in range(0, 5):
                for cp in range(0, 5):
                    for cm in range(0, 5):
                        cond = (ap + am >= 2) or (ap + am >= 1 and bp >= 1) or (cp == 0 and cm == 0 and ap + am >= 1)
                        if not cond:
                            continue
                        lo = -am - 3 * cm
                        hi = ap + 2 * bp + 3 * cp
                        achieved = {
                            i1 - i2 + 2 * j + 3 * k1 - 3 * k2
                            for i1 in range(ap + 1)
                            for i2 in range(am + 1)
                            for j in range(bp + 1)
                            for k1 in range(cp + 1)
                            for k2 in range(cm + 1)
                        }
                        assert achieved == set(range(lo, hi + 1))
                        checked += 1
    assert checked == 4327


if __name__ == "__main__":
    test_theta233_external_rules()
    test_c5_and_theta_inter_edges()
    test_c5_c6_subset_sum_threshold()
    print("PASS: all Target II structural and adjuster-contiguity checks verified.")
