#!/usr/bin/env python3
"""
Exact (zero-float) verification script for Collatz Explorer 2 (Wave 7):
Global NO-ESCAPE Coupling, Escape-Anchor Shell Forcing, Window-Escape Defect,
First-Crossing Diophantine Rigidity, and 3-adic Side-Branch Fertility.
"""

from fractions import Fraction
import json
import sys


def v2(n: int) -> int:
    assert n > 0
    return (n & -n).bit_length() - 1


def syracuse(n: int) -> int:
    assert n > 0 and n % 2 == 1
    m = 3 * n + 1
    return m >> v2(m)


def verify_affine_and_coupling(limit_odd: int = 5001, steps: int = 25) -> dict:
    """Verify exact affine identity, 3-adic coupling, ascent-sector bound, and 3-adic side-branch fertility."""
    checked_pairs = 0
    max_ascent_excess_verified = 0
    for n0 in range(1, limit_odd + 1, 2):
        n = n0
        A = 0
        C = 0
        u = 0
        for k in range(steps):
            assert (1 << A) * n == (3 ** k) * n0 + C
            if k >= 1:
                mod3k = 3 ** k
                assert ((1 << A) * n - C) % mod3k == 0
                assert n % 3 != 0
            assert 2 * k - u <= A
            if (1 << A) < (3 ** k):
                assert (4 ** k) < (3 ** k) * (1 << u)
                max_ascent_excess_verified = max(max_ascent_excess_verified, k)

            a = v2(3 * n + 1)
            nxt = (3 * n + 1) >> a
            assert nxt == syracuse(n)
            assert 2 * nxt <= 3 * n + 1
            assert nxt % 3 != 0

            assert (nxt > n) == (a == 1) == (n % 4 == 3)
            if a == 1:
                assert nxt % 3 == 2
                u += 1

            eps = 1 if nxt % 3 == 2 else 2
            candidates = [((1 << (2 * r + eps)) * nxt - 1) // 3 for r in range(3)]
            for cand in candidates:
                assert cand % 2 == 1 and syracuse(cand) == nxt
            coprime3 = [c for c in candidates if c % 3 != 0]
            assert len(coprime3) == 2
            side = [c for c in coprime3 if c != n]
            assert len(side) >= 1
            bound = 32 * nxt if nxt % 3 == 2 else 64 * nxt
            assert 3 * side[0] + 1 <= bound

            C = 3 * C + (1 << A)
            A += a
            n = nxt
            checked_pairs += 1

    return {
        "status": "PASS",
        "odd_starts_checked": (limit_odd + 1) // 2,
        "steps_per_start": steps,
        "total_transitions_verified": checked_pairs,
        "max_escape_prefix_k_seen": max_ascent_excess_verified,
    }


def verify_first_crossing_rigidity(test_values: list[int]) -> dict:
    """Verify exact first-crossing Diophantine inequality on high-excursion odd integers."""
    records = []
    for m in test_values:
        assert m % 2 == 1 and m > 1
        n = m
        A = 0
        C = 0
        k = 0
        while True:
            a = v2(3 * n + 1)
            C = 3 * C + (1 << A)
            A += a
            k += 1
            n = (3 * n + 1) >> a
            assert (1 << A) * n == (3 ** k) * m + C
            if (1 << A) > (3 ** k):
                assert C <= k * (3 ** (k - 1))
                if n > m:
                    assert 3 * ((1 << A) - (3 ** k)) * m < k * (3 ** k)
                records.append({
                    "m": m,
                    "first_crossing_k": k,
                    "A_k": A,
                    "still_above_m": n > m,
                })
                break
    return {"status": "PASS", "records": records}


def verify_escape_cylinder_dp(max_K: int = 25) -> dict:
    """Exact rational (Fraction) DP for 2-adic density rho_K and 3-adic output bias on B_K."""
    dp = {(0, 0): Fraction(1, 1)}
    summary = []
    for K in range(1, max_K + 1):
        pow3 = 3 ** K
        max_A = pow3.bit_length() - 1
        if (1 << max_A) >= pow3:
            max_A -= 1
        new_dp = {}
        for (A_prev, c_prev), w in dp.items():
            c_new = (3 * c_prev + pow(2, A_prev, 9)) % 9
            for a in range(1, max_A - A_prev + 1):
                A_new = A_prev + a
                key = (A_new, c_new)
                new_dp[key] = new_dp.get(key, Fraction(0, 1)) + w * Fraction(1, 1 << a)
        dp = new_dp
        tot = sum(dp.values(), Fraction(0, 1))
        m3 = {1: Fraction(0, 1), 2: Fraction(0, 1)}
        for (A_K, c_K), w in dp.items():
            inv2A_9 = pow(pow(2, A_K, 9), -1, 9)
            r3 = ((c_K * inv2A_9) % 9) % 3
            assert r3 in (1, 2)
            m3[r3] += w
        assert m3[2] * 3 >= tot * 2, f"Bias failed at K={K}: {m3[2]}/{tot}"
        if K in (1, 2, 3, 4, 5, 10, 15, 20, 25):
            summary.append({
                "K": K,
                "max_A": max_A,
                "rho_K_num": tot.numerator,
                "rho_K_den": tot.denominator,
                "p_mod3_eq2_num": (m3[2] / tot).numerator,
                "p_mod3_eq2_den": (m3[2] / tot).denominator,
            })
    return {
        "status": "PASS",
        "max_K": max_K,
        "bias_ge_two_thirds_for_all_K_1_to_25": True,
        "checkpoints": summary,
    }


def main() -> int:
    r1 = verify_affine_and_coupling(limit_odd=5001, steps=25)
    r2 = verify_first_crossing_rigidity([3, 7, 27, 31, 47, 63, 703, 77031, 63728127])
    r3 = verify_escape_cylinder_dp(max_K=25)
    out = {
        "affine_and_coupling": r1,
        "first_crossing_rigidity": r2,
        "escape_cylinder_exact_dp": r3,
        "overall": "PASS",
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
