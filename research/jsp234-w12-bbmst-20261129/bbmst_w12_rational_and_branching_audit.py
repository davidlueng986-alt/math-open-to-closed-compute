#!/usr/bin/env python3
"""
Wave 12 Exact Rational & Small-Modulus Branching Audit for JSP-000234 (Erdos Problem #273).

Verifies with exact rational (fractions.Fraction) arithmetic:
  1. Multi-prime shifted-prime BBMST principal-term reduction factors for
     S = {3,5,7,11}, {3,5,7,11,13}, {3,5,7,11,13,17}, {3,5,7,11,13,17,19}.
  2. Distorted local-factor ratio at r = 13 when r >= P_0 with delta = 1/4.
  3. Elementary 30030-wheel convergence exponent alpha < 4/5 < 1 at Q_end = 500000 and 5000000.
  4. Exact rational small-modulus branching barrier for M_0 = {4, 6} (L = 12),
     including exact worst-case uncovered density 7/12 and exact (p=2,3) distortion multiplier.
  5. Exact rational summary of C++20 hybrid BBMST audit totals for P_0 = 13 and P_0 = 11.
"""
from fractions import Fraction


def local_ratio_undistorted(r: int) -> Fraction:
    """Exact principal-term BBMST local-factor ratio at prime r < P_0."""
    num = Fraction((r - 2) ** 2, (r - 1) ** 2) + Fraction(2 * (r - 2), (r - 1) ** 2) + Fraction(r + 1, (r - 1) ** 2)
    den = Fraction(r * (r + 1), (r - 1) ** 2)
    res = num / den
    assert res == Fraction(r * r - r + 1, r * (r + 1))
    return res


def local_ratio_distorted(r: int, delta: Fraction) -> Fraction:
    """Exact principal-term BBMST local-factor ratio at prime r >= P_0 with distortion delta."""
    inv_1md = Fraction(1, 1) / (1 - delta)
    c0 = Fraction(r - 2, r - 1)
    num = c0 * c0 + inv_1md * (2 * c0 / (r - 1) + Fraction(r + 1, (r - 1) ** 2))
    den = 1 + inv_1md * Fraction(3 * r - 1, (r - 1) ** 2)
    return num / den


def main() -> None:
    print("=== 1. EXACT RATIONAL MULTI-PRIME SHIFTED-PRIME BBMST REDUCTIONS ===")
    sets = [
        ("W11 4-prime", [3, 5, 7, 11]),
        ("W12 5-prime", [3, 5, 7, 11, 13]),
        ("W12 6-prime", [3, 5, 7, 11, 13, 17]),
        ("W12 7-prime", [3, 5, 7, 11, 13, 17, 19]),
    ]
    for label, S in sets:
        prod = Fraction(1, 1)
        for r in S:
            prod *= local_ratio_undistorted(r)
        print(f"  {label:12s} S={str(S):24s}: {prod} = {float(prod):.8f} ({float(1/prod):.4f}x cut)")

    delta = Fraction(1, 4)
    r13_dist = local_ratio_distorted(13, delta)
    r11_dist = local_ratio_distorted(11, delta)
    print(f"\n  Distorted (delta=1/4) at r=13: {r13_dist} = {float(r13_dist):.8f}")
    print(f"  Distorted (delta=1/4) at r=11: {r11_dist} = {float(r11_dist):.8f}")

    print("\n=== 2. EXACT 30030-WHEEL CONVERGENCE EXPONENT (delta = 1/4) ===")
    wheel = Fraction(5760, 30030)
    assert wheel == Fraction(192, 1001)
    for Qe in [500000, 5000000]:
        c0 = Fraction((3 * Qe - 1) * Qe, (Qe - 1) ** 2)
        alpha = (c0 / (1 - delta)) * wheel
        assert alpha < Fraction(4, 5)
        print(f"  Q_end={Qe:7d}: alpha = {float(alpha):.8f} < 4/5 = 0.8 (exact < 4/5 verified)")

    print("\n=== 3. EXACT RATIONAL SMALL-MODULUS BRANCHING BARRIER: M_0 = {4, 6} (L = 12) ===")
    for a6 in [0, 1, 2]:
        U0 = [x for x in range(12) if x % 4 != 0 and x % 6 != a6]
        rho0 = Fraction(len(U0), 12)
        mu = {}
        for g in [1, 2, 3, 4, 6, 12]:
            counts = {}
            for u in U0:
                counts[u % g] = counts.get(u % g, 0) + 1
            mu[g] = Fraction(max(counts.values()) * g, len(U0))
        f_r3 = (Fraction(1, 2) * mu[2] + Fraction(5, 2) * mu[4]) * Fraction(1, 4) + \
               (Fraction(1, 2) * mu[6] + Fraction(5, 2) * mu[12]) * Fraction(3, 2)
        mult_r3 = f_r3 / Fraction(21, 4)
        print(f"  a4=0, a6={a6}: |U0|={len(U0)}/12 (rho0={rho0}), 1/rho0={1/rho0} ({float(1/rho0):.6f}), "
              f"mult_r3={mult_r3} ({float(mult_r3):.6f})")
        if a6 == 1:
            assert rho0 == Fraction(7, 12)
            assert mult_r3 == Fraction(250, 147)

    print("\n=== 4. EXACT RATIONAL AUDIT TOTALS (UPPER-ROUNDED AT 10^-6 FROM C++20 VERIFIER) ===")
    p13_fin = Fraction(774578 + 154585 + 15386, 10**6)
    p13_elem = p13_fin + Fraction(41936, 10**6)
    p13_rs = p13_fin + Fraction(14132, 10**6)
    assert p13_elem < 1 and p13_rs < 1
    print(f"  P0=13 (min P^+(m) <= 11): TOT_ELEM <= {p13_elem} ({float(p13_elem):.6f}) < 1, "
          f"TOT_RS <= {p13_rs} ({float(p13_rs):.6f}) < 1")

    p11_exact = Fraction(63250 + 51683 + 37431 + 31932 + 50911, 10**6)
    p11_tiers = Fraction(623550 + 111544 + 10655, 10**6)
    p11_elem = p11_exact + p11_tiers + Fraction(8181, 10**6)
    p11_rs = p11_exact + p11_tiers + Fraction(2611, 10**6)
    assert p11_elem < 1 and p11_rs < 1
    print(f"  P0=11 (min P^+(m) <=  7): TOT_ELEM <= {p11_elem} ({float(p11_elem):.6f}) < 1, "
          f"TOT_RS <= {p11_rs} ({float(p11_rs):.6f}) < 1")
    print("\nALL EXACT RATIONAL ASSERTIONS PASSED!")


if __name__ == "__main__":
    main()
