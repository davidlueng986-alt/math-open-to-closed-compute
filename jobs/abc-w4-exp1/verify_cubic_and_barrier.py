#!/usr/bin/env python3
"""Exact zero-float verification for ABC Explorer 1:
1. Cubic exception-free ROOT transport (odd-c degree 3, even-c degree 6)
2. Universal homogeneous polynomial PRODUCT barrier check
"""
from fractions import Fraction
from math import gcd, isqrt
import json
import pathlib
import sys


def prime_factors(n: int):
    factors = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        factors.append(n)
    return factors


def rad(n: int) -> int:
    assert n > 0
    r = 1
    for p in prime_factors(n):
        r *= p
    return r


def is_square(n: int) -> bool:
    if n < 0:
        return False
    r = isqrt(n)
    return r * r == n


def is_T_image(a: int, b: int, c: int) -> bool:
    assert a > 0 and b > 0 and a + b == c and gcd(a, b) == 1 and c % 2 == 1
    odd_summand = a if a % 2 == 1 else b
    return is_square(c) and is_square(odd_summand)


def main():
    out = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(".")
    out.mkdir(parents=True, exist_ok=True)
    odd_checked = 0
    even_checked = 0
    max_odd_rad_ratio = Fraction(0, 1)
    max_even_rad_ratio = Fraction(0, 1)

    for c in range(3, 251, 2):
        for a in range(1, c):
            b = c - a
            if gcd(a, b) != 1 or b % 2 != 0:
                continue
            A, B, C = c**3 - b**3, b**3, c**3
            assert A > 0 and B > 0 and A + B == C
            assert gcd(A, B) == 1 and C % 2 == 1 and A % 2 == 1 and B % 2 == 0
            assert not is_T_image(A, B, C)
            R = rad(a * b * c)
            R_new = rad(A * B * C)
            assert R_new <= R * (c * c + b * c + b * b) < 3 * R * c * c
            ratio = Fraction(R_new, R * c * c)
            if ratio > max_odd_rad_ratio:
                max_odd_rad_ratio = ratio
            odd_checked += 1

    for c in range(2, 161, 2):
        for a in range(1, c):
            b = c - a
            if gcd(a, b) != 1:
                continue
            a1, b1, c1 = b * b, 4 * a * c, (a + c) ** 2
            assert a1 + b1 == c1 and gcd(a1, b1) == 1 and c1 % 2 == 1 and b1 % 2 == 0
            A, B, C = c1**3 - b1**3, b1**3, c1**3
            assert A + B == C and gcd(A, B) == 1 and C % 2 == 1
            assert not is_T_image(A, B, C)
            R = rad(a * b * c)
            R_new = rad(A * B * C)
            l = a + c
            assert C == l**6
            assert R_new < 3 * R * (l**5)
            ratio = Fraction(R_new, R * (l**5))
            if ratio > max_even_rad_ratio:
                max_even_rad_ratio = ratio
            even_checked += 1

    barrier_cases = 0
    for d in range(1, 15):
        for ea in range(0, 3 * d + 1):
            k_old_max = 2 if ea == 0 else 3
            for k_old in range(0, k_old_max + 1):
                d_new_min = d + 2 - k_old
                for num in range(1, 11):
                    theta = Fraction(num, 10)
                    bound = Fraction(d - d_new_min, 1) - Fraction(ea, 3) * theta
                    target = max(Fraction(0, 1), Fraction(1, 1) - theta / 3)
                    assert bound <= target
                    barrier_cases += 1

    res = {
        "status": "CHECKED",
        "problem_resolution": "unknown",
        "odd_cubic_roots_checked": odd_checked,
        "even_degree6_roots_checked": even_checked,
        "max_odd_rad_ratio": str(max_odd_rad_ratio),
        "max_even_rad_ratio": str(max_even_rad_ratio),
        "barrier_rational_grid_cases": barrier_cases,
    }
    (out / "exact_checks_result.json").write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
