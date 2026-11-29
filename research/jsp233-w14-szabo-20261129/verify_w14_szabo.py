#!/usr/bin/env python3
"""
Exact zero-float verification suite for Wave 14 (JSP-000233 / Erdos Problem #272):
1. Exhaustive verification of the Forest-AP Induction Bound:
     |D_u(M)| <= |A_u(M)| + |M| - 1  for all non-empty M subset [0, N) \ {u}, N = 3..11.
2. Exhaustive verification of the Centered-5-AP Double-Hit Lemma for all APs A superset C_d(u), N = 5..10.
3. Exact verification of the Interval-Miss Family (a=1, b=1) for N = 5..20:
     AP-intersecting, |F| = C(N, 2) + 1, min_miss = 3 (N=5) and min_miss = 4 (N>=6).
"""
import time


def is_nonempty_ap_set(S):
    if not S:
        return False
    if len(S) <= 2:
        return True
    arr = sorted(S)
    d = arr[1] - arr[0]
    return all(arr[i] - arr[i - 1] == d for i in range(2, len(arr)))


def verify_forest_ap_bound(max_N=11):
    """Exhaustively check |D_u(M)| <= |A_u(M)| + |M| - 1 for all non-empty M."""
    t0 = time.time()
    total_checked = 0
    tight_cases = 0
    for N in range(3, max_N + 1):
        u = (N - 1) // 2
        others = [x for x in range(N) if x != u]
        max_d = min(u, N - 1 - u) // 2
        c5_punc = {
            d: {u - 2 * d, u - d, u + d, u + 2 * d}
            for d in range(1, max_d + 1)
        }
        ap_pairs = set()
        for i in range(len(others)):
            for j in range(i + 1, len(others)):
                x, y = others[i], others[j]
                if is_nonempty_ap_set({u, x, y}):
                    ap_pairs.add((x, y))

        for mask in range(1, 1 << len(others)):
            M = [others[i] for i in range(len(others)) if (mask >> i) & 1]
            Mset = set(M)
            D_cnt = sum(1 for d in range(1, max_d + 1) if len(c5_punc[d] & Mset) >= 2)
            A_cnt = 0
            for i in range(len(M)):
                for j in range(i + 1, len(M)):
                    if (M[i], M[j]) in ap_pairs:
                        A_cnt += 1
            assert D_cnt <= A_cnt + len(M) - 1, f"Failed at N={N}, u={u}, M={M}"
            if D_cnt == A_cnt + len(M) - 1 and D_cnt > 0:
                tight_cases += 1
            total_checked += 1
    dt = time.time() - t0
    print(f"[PASS] Forest-AP Induction Bound: {total_checked} non-empty sets checked (N=3..{max_N}), {tight_cases} tight nontrivial cases, t={dt:.2f}s")


def verify_centered_5ap_double_hit(max_N=10):
    """Verify that for any AP A superset C_d(u) of step d and any B not containing u with A cap B a non-empty AP, |(C_d(u) \ {u}) \ B| >= 2."""
    t0 = time.time()
    total_checked = 0
    for N in range(5, max_N + 1):
        for u in range(2, N - 2):
            max_d = min(u, N - 1 - u) // 2
            for d in range(1, max_d + 1):
                c5p = {u - 2 * d, u - d, u + d, u + 2 * d}
                a_max = u // d
                b_max = (N - 1 - u) // d
                A_full = {u + k * d for k in range(-a_max, b_max + 1)}
                A_punc = sorted(A_full - {u})
                for mask in range(1, 1 << len(A_punc)):
                    S = {A_punc[i] for i in range(len(A_punc)) if (mask >> i) & 1}
                    if is_nonempty_ap_set(S):
                        missed = c5p - S
                        assert len(missed) >= 2, f"Failed at N={N}, u={u}, d={d}, S={S}"
                        total_checked += 1
    dt = time.time() - t0
    print(f"[PASS] Centered-5-AP Double-Hit Lemma: {total_checked} valid (A, B) intersections checked (N=5..{max_N}), t={dt:.2f}s")


def verify_interval_miss_family(max_N=20):
    """Verify the (a=1, b=1) 4-interval family for N = 5..max_N."""
    t0 = time.time()
    for N in range(5, max_N + 1):
        F_bar = [
            frozenset(range(1, N)),
            frozenset(range(1, N - 1)),
            frozenset(range(2, N)),
            frozenset(range(2, N - 1)),
        ]
        F_0 = []
        for x in range(2, N - 1):
            F_0.append(frozenset({0, x}))
        for x in range(1, N):
            for y in range(x + 1, N):
                if (x, y) != (1, N - 1):
                    F_0.append(frozenset({0, x, y}))
        F = F_bar + F_0
        assert len(set(F)) == len(F)
        expected = N * (N - 1) // 2 + 1
        assert len(F) == expected, f"Size mismatch at N={N}: {len(F)} vs {expected}"
        for i in range(len(F)):
            for j in range(i + 1, len(F)):
                assert is_nonempty_ap_set(F[i] & F[j]), f"Invalid intersection at N={N}: {F[i]} & {F[j]}"
        misses = [sum(1 for A in F if u not in A) for u in range(N)]
        assert misses[0] == 4
        expected_min_miss = 3 if N == 5 else 4
        assert min(misses) == expected_min_miss, f"min_miss != {expected_min_miss} at N={N}: {misses}"
    dt = time.time() - t0
    print(f"[PASS] Interval-Miss (1,1) Family: verified for all N=5..{max_N} (|F| = C(N,2)+1, min_miss = 3 at N=5, 4 for N>=6), t={dt:.2f}s")


if __name__ == "__main__":
    verify_forest_ap_bound(11)
    verify_centered_5ap_double_hit(10)
    verify_interval_miss_family(20)
