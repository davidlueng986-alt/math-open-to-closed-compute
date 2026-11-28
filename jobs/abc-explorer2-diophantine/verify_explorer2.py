#!/usr/bin/env python3
"""
Exact finite verification script for ABC Explorer 2:
  1. Cubic Belyi map Phi_3(a, b) = (a^2(a+3b)/g, b^2(3a+b)/g, (a+b)^3/g):
     - Exact identity, g | 8 (g = 1 for odd c, g in {2, 4, 8} for even c),
     - Sharp radical bound R' <= 4 * R * c^2,
     - Exact parameter transfer delta = eps / (3 + 2*eps).
  2. Quantitative Schmidt Subspace Theorem double-product identity & record checks.
  3. Arithmetic derivative Wronskian defect on high-quality ABC triples.
"""
from fractions import Fraction
from math import gcd, log
import json


def prime_factors(n: int) -> dict:
    assert n >= 1
    fac = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            fac[d] = e
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def rad(n: int) -> int:
    r = 1
    for p in prime_factors(n):
        r *= p
    return r


def arith_deriv(n: int) -> int:
    if n <= 1:
        return 0
    fac = prime_factors(n)
    return sum((n // p) * e for p, e in fac.items())


def verify_cubic_belyi(limit: int = 250) -> dict:
    g_odd = set()
    g_even = set()
    checked = 0
    max_ratio = 0.0
    max_ratio_triple = None
    for c in range(2, limit + 1):
        for a in range(1, c):
            b = c - a
            if gcd(a, b) != 1:
                continue
            checked += 1
            A0 = a * a * (a + 3 * b)
            B0 = b * b * (3 * a + b)
            C0 = c ** 3
            assert A0 + B0 == C0
            g = gcd(A0, B0)
            assert C0 % g == 0
            assert 8 % g == 0
            if c % 2 == 1:
                assert g == 1
                g_odd.add(g)
            else:
                assert g in (2, 4, 8)
                g_even.add(g)
            A, B, C = A0 // g, B0 // g, C0 // g
            assert A > 0 and B > 0 and C > 0 and A + B == C
            assert gcd(A, B) == 1
            R = rad(a * b * c)
            R_new = rad(A * B * C)
            assert (a + 3 * b) * (3 * a + b) <= 4 * c * c
            assert R_new <= 4 * R * c * c
            ratio = R_new / (R * c * c)
            if ratio > max_ratio:
                max_ratio = ratio
                max_ratio_triple = [a, b, c]
    return {
        "limit_c": limit,
        "primitive_triples_checked": checked,
        "g_values_odd_c": sorted(g_odd),
        "g_values_even_c": sorted(g_even),
        "max_R_new_over_R_c2": round(max_ratio, 6),
        "max_ratio_triple": max_ratio_triple,
        "theoretical_sharp_upper_bound": 4,
    }


def verify_records() -> list:
    records = [
        ("Reyssat", 2, 3**10 * 109, 23**5),
        ("de_Weger", 1, 2 * 3**7, 5**4 * 7),
        ("Nitaj", 11**2, 3**2 * 5**6 * 7**3, 2**21 * 23),
        ("Masser_81", 1, 80, 81),
        ("Small_32", 5, 27, 32),
        ("Small_125", 1, 124, 125),
    ]
    rows = []
    for name, a, b, c in records:
        assert a + b == c and gcd(a, b) == 1
        R = rad(a * b * c)
        q = log(c) / log(R)
        A0, B0, C0 = a * a * (a + 3 * b), b * b * (3 * a + b), c ** 3
        g = gcd(A0, B0)
        assert 8 % g == 0
        A, B, C = A0 // g, B0 // g, C0 // g
        R3 = rad(A * B * C)
        q3 = log(C) / log(R3)
        assert R3 <= 4 * R * c * c
        H = max(a, b)
        pi_sst = Fraction(a * b, H * H) * Fraction(1, a * b * c)
        assert pi_sst == Fraction(1, H * H * c)
        Da, Db, Dc = arith_deriv(a), arith_deriv(b), arith_deriv(c)
        W = a * Db - b * Da
        delta = Dc - Da - Db
        ab_excess = (a * b) // rad(a * b)
        c_excess = c // rad(c)
        abc_excess = (a * b * c) // R
        assert W % ab_excess == 0
        assert (W % abc_excess == 0) == (delta % c_excess == 0)
        rows.append({
            "name": name,
            "a": a,
            "b": b,
            "c": c,
            "rad_abc": R,
            "quality": round(q, 6),
            "phi3_gcd": g,
            "phi3_quality": round(q3, 6),
            "c_excess": c_excess,
            "wronskian_full_divisible": (W % abc_excess == 0),
        })
    return rows


def verify_epsilon_transfer() -> dict:
    checks = 0
    for num in range(1, 21):
        for den in range(1, 11):
            eps = Fraction(num, den)
            delta_cubic = eps / (3 + 2 * eps)
            assert 0 < delta_cubic < Fraction(1, 2)
            assert (1 + delta_cubic) / (1 - 2 * delta_cubic) == 1 + eps
            delta_sst = eps / (2 + eps)
            assert 0 < delta_sst < 1
            assert (1 + delta_sst) / (1 - delta_sst) == 1 + eps
            checks += 1
    return {"exact_rational_epsilon_identities_checked": checks}


def main():
    out = {
        "status": "CHECKED",
        "scope": "Exact finite verification of Cubic Belyi map Phi_3, SST double-product identity, epsilon parameter transfer, and arithmetic Wronskian defect. Does not prove or disprove full ABC.",
        "cubic_belyi": verify_cubic_belyi(250),
        "record_triples": verify_records(),
        "epsilon_transfer": verify_epsilon_transfer(),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
