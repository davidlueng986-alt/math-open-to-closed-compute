#!/usr/bin/env python3
"""
Exact zero-float verification for Collatz Explorer 1 (Wave 7):
  1. Three-Octave (M_odd < 8m) Mantissa Circle-Rotation Rigidity sharpness witness
     on the 3n-1 cycle {17, 25, 37, 55, 41, 61, 91} (exact +4 mod 7 rotation).
  2. Sturmian Coprimality Theorem: gcd(W_Sturm(r, N), |2^N - 3^r|) == 1
     for all coprime 2 <= r <= 60, r < N < 2r.
  3. Exact Sturmian Prefix Formula: B_j == (j*N - 1) // r for all 1 <= j <= r-1.
  4. Exact Two-Octave Configuration Count: |E_2(r, N)| == 3^(k-1) * 2^(r - 2k)
     and exhaustive zero-solution check for all 2 <= r <= 16, 2^N > 3^r, gcd(r, N) = 1.
  5. Exhaustive 1-upper-octave Sturmian check for all 2 <= r <= 200 (minimal N with 2^N > 3^r).
  6. Exact Perturbed Gap Identity check on all two-octave configurations for r <= 10.

100% exact integer / Fraction arithmetic. Zero floating-point operations.
"""

from fractions import Fraction
from math import gcd
import sys


def sturmian_b_and_ranks(r: int, k: int):
    """Return (b_seq, ranks, B) for the unique Sturmian rotation of (r, k)."""
    b_seq = []
    ranks = []
    cur = 0
    for _ in range(r):
        ranks.append(cur)
        if cur < k:
            b_seq.append(1)
            cur = cur + r - k
        else:
            b_seq.append(2)
            cur = cur - k
    assert cur == 0, "Rotation did not close"
    assert len(set(ranks)) == r, "Rotation not primitive"
    B = [0] * r
    for j in range(1, r):
        B[j] = B[j - 1] + b_seq[j - 1]
    return b_seq, ranks, B


def verify_sharpness_witness_17():
    """Verify the 3n-1 cycle {17, 25, 37, 55, 41, 61, 91} realizes exact +4 mod 7 rotation."""
    cyc = [17, 25, 37, 55, 41, 61, 91]
    r = len(cyc)
    m = min(cyc)
    assert m == 17 and max(cyc) == 91 and max(cyc) < 8 * m
    a_seq, e_seq, M_seq = [], [], []
    for j in range(r):
        val = 3 * cyc[j] - 1
        a = 0
        while val % 2 == 0:
            val //= 2
            a += 1
        assert val == cyc[(j + 1) % r]
        a_seq.append(a)
        e = 0
        while (1 << (e + 1)) * m <= cyc[j]:
            e += 1
        assert e in (0, 1, 2)
        e_seq.append(e)
        M_seq.append(cyc[j] << (2 - e))

    N = sum(a_seq)
    k = 2 * r - N
    assert (r, N, k) == (7, 11, 3)
    b_seq = [a_seq[j] + e_seq[(j + 1) % r] - e_seq[j] for j in range(r)]
    assert all(b in (1, 2) for b in b_seq)

    order = sorted(range(r), key=lambda j: M_seq[j])
    rank_of = {idx: rk for rk, idx in enumerate(order)}
    for j in range(r):
        rk = rank_of[j]
        nxt_rk = rank_of[(j + 1) % r]
        expected_rk = (rk + r - k) % r
        assert nxt_rk == expected_rk, f"Rank mismatch at j={j}: {nxt_rk} != {expected_rk}"
    print("[PASS] Sharpness witness 3n-1 cycle {17..91}: exact +4 mod 7 three-octave rotation (M_odd/m = 91/17 < 8).")


def verify_sturmian_coprimality_and_prefix(r_max: int = 60):
    checked = 0
    for r in range(2, r_max + 1):
        for N in range(r + 1, 2 * r):
            if gcd(r, N) != 1:
                continue
            k = 2 * r - N
            b_seq, _, B = sturmian_b_and_ranks(r, k)
            for j in range(1, r):
                assert B[j] == (j * N - 1) // r, f"B_j mismatch at r={r}, N={N}, j={j}"
            D = abs((1 << N) - 3 ** r)
            W = sum((3 ** (r - 1 - j)) * (1 << B[j]) for j in range(r))
            assert gcd(W, D) == 1, f"Coprimality failed at r={r}, N={N}"
            checked += 1
    print(f"[PASS] Sturmian Coprimality & B_j = floor((jN-1)/r): {checked} coprime pairs (2 <= r <= {r_max}), 0 failures.")


def verify_two_octave_enumeration_and_gap_identity(r_max: int = 16):
    total_pairs = 0
    total_configs = 0
    gap_checks = 0
    for r in range(2, r_max + 1):
        for N in range(r + 1, 2 * r):
            if (1 << N) <= 3 ** r or gcd(r, N) != 1:
                continue
            k = 2 * r - N
            assert 2 * k < r, "Positive cycle must satisfy 2k < r"
            b_seq, ranks, B = sturmian_b_and_ranks(r, k)
            for j in range(r):
                if b_seq[j] == 1:
                    assert b_seq[(j + 1) % r] == 2
            D = (1 << N) - 3 ** r

            count_e = 0
            p3 = [3 ** (r - 1 - j) for j in range(r)]
            p2B = [1 << B[j] for j in range(r)]
            W_sturm = sum(p3[j] * p2B[j] for j in range(r))

            idx_of_rank = [0] * r
            for j, rk in enumerate(ranks):
                idx_of_rank[rk] = j

            gap_path = []
            cur_g = r - 1 - k
            for _ in range(r - 1):
                gap_path.append(cur_g)
                if cur_g < k:
                    cur_g = cur_g + r - k
                else:
                    cur_g = cur_g - k
            assert gap_path[-1] == k - 1

            P = [0] * (r - 1)
            for t in range(1, r - 1):
                b_prev = 1 if gap_path[t - 1] < k else 2
                P[t] = P[t - 1] + b_prev

            def dfs(pos: int, prev_e: int, cur_e: list, cur_W: int):
                nonlocal count_e, gap_checks
                if pos == r:
                    count_e += 1
                    assert cur_W % D != 0, f"FOUND INTEGER TWO-OCTAVE CYCLE! r={r}, N={N}, e={cur_e}"
                    if r <= 10:
                        m_frac = Fraction(cur_W, D)
                        n_frac = [None] * r
                        n_frac[0] = m_frac
                        for j in range(r - 1):
                            a_j = b_seq[j] + cur_e[j] - cur_e[j + 1]
                            n_frac[j + 1] = (3 * n_frac[j] + 1) / (1 << a_j)
                        ntilde_rank = [n_frac[idx_of_rank[i]] / (1 << cur_e[idx_of_rank[i]]) for i in range(r)]
                        e_rank = [cur_e[idx_of_rank[i]] for i in range(r)]
                        d_km1 = ntilde_rank[k] - ntilde_rank[k - 1]
                        delta_rank = [Fraction(1, 1 << e_rank[i + 1]) - Fraction(1, 1 << e_rank[i]) for i in range(r - 1)]
                        C0 = 3 * delta_rank[k - 1] + 4 - 2 * Fraction(1, 1 << e_rank[r - 1])
                        rhs = (3 ** (r - 2)) * C0 + 8 * sum(
                            (3 ** (r - 3 - t)) * (1 << P[t]) * delta_rank[gap_path[t]]
                            for t in range(r - 2)
                        )
                        assert D * d_km1 == rhs, f"Gap identity mismatch at r={r}, N={N}, e={cur_e}"
                        gap_checks += 1
                    return
                cur_e.append(0)
                dfs(pos + 1, 0, cur_e, cur_W)
                cur_e.pop()
                if 1 - prev_e <= b_seq[pos - 1] - 1:
                    cur_e.append(1)
                    dfs(pos + 1, 1, cur_e, cur_W - p3[pos] * (p2B[pos] >> 1))
                    cur_e.pop()

            dfs(1, 0, [0], W_sturm)
            expected_count = (3 ** (k - 1)) * (1 << (r - 2 * k))
            assert count_e == expected_count, f"Count mismatch at r={r}, N={N}: {count_e} != {expected_count}"
            total_pairs += 1
            total_configs += count_e

    print(f"[PASS] Two-octave exact count |E_2(r,N)| = 3^(k-1)*2^(r-2k) & zero integer cycles for all r <= {r_max}: "
          f"{total_pairs} (r,N) pairs, {total_configs} configurations, {gap_checks} exact Perturbed Gap Identity checks.")


def verify_one_upper_octave_up_to(r_max: int = 200):
    checked = 0
    for r in range(2, r_max + 1):
        N = (3 ** r).bit_length()
        if (1 << N) <= 3 ** r:
            N += 1
        if gcd(r, N) != 1 or N >= 2 * r:
            continue
        k = 2 * r - N
        b_seq, _, B = sturmian_b_and_ranks(r, k)
        D = (1 << N) - 3 ** r
        p3 = [1] * r
        for i in range(1, r):
            p3[i] = (p3[i - 1] * 3) % D
        W_mod = 0
        for j in range(r):
            W_mod = (W_mod + p3[r - 1 - j] * pow(2, B[j], D)) % D
        for j in range(1, r):
            if b_seq[j - 1] == 2:
                checked += 1
                term = (p3[r - 1 - j] * pow(2, B[j] - 1, D)) % D
                assert (W_mod - term) % D != 0, f"1-upper-octave hit at r={r}, N={N}, j={j}"
    print(f"[PASS] 1-upper-octave Sturmian exact check for all minimal-N coprime r <= {r_max}: {checked} candidates, 0 hits.")


if __name__ == "__main__":
    verify_sharpness_witness_17()
    verify_sturmian_coprimality_and_prefix(60)
    verify_two_octave_enumeration_and_gap_identity(16)
    verify_one_upper_octave_up_to(200)
    print("ALL EXACT CHECKS PASSED (ZERO FLOATS).")
