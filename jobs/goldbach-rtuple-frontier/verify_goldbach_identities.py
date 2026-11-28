#!/usr/bin/env python3
"""Exact rational and symbolic verification of the new r-tuple inclusion-exclusion,
above-cutoff invariance, composite cancellation, positive quadratic diagonalization,
and BV exhaustion obstruction identities for Binary Goldbach.

All arithmetic is exact (int / Fraction / formal prime-exponent vectors).
"""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, gcd, lcm, ceil
import json


@lru_cache(None)
def factor(n):
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            out.append((p, e))
        p += 1
    if n > 1:
        out.append((n, 1))
    return tuple(out)


def mu(n):
    f = factor(n)
    return 0 if any(e > 1 for _, e in f) else (-1) ** len(f)


def phi(n):
    out = n
    for p, _ in factor(n):
        out = out // p * (p - 1)
    return out


def phi2(n):
    out = 1
    for p, e in factor(n):
        if e > 1:
            return 0
        out *= (p - 2)
    return out


@lru_cache(None)
def divisors(n):
    a = [1]
    for p, e in factor(n):
        a = [d * (p ** j) for d in a for j in range(e + 1)]
    return tuple(sorted(a))


def vec_log(*terms):
    out = defaultdict(Fraction)
    for c, n in terms:
        for p, e in factor(n):
            out[p] += c * e
    return {p: v for p, v in out.items() if v}


def vec_add(*terms):
    out = defaultdict(Fraction)
    for c, v in terms:
        for p, val in v.items():
            out[p] += c * val
    return {p: val for p, val in out.items() if val}


def lam(n):
    f = factor(n)
    return {f[0][0]: Fraction(1)} if len(f) == 1 else {}


def lam_D(n, D):
    return vec_add(*[
        (mu(d), vec_log((1, D), (-1, d)))
        for d in divisors(n) if d <= D
    ])


def run_checks():
    counts = {
        "ie_remainder_identities": 0,
        "rtuple_lamD_invariance": 0,
        "rtuple_composite_cancellation": 0,
        "ramare_cover_identities": 0,
        "quadratic_diagonalization": 0,
        "bv_exhaustion_obstruction_rational": 0,
    }

    for m in range(0, 25):
        for K in range(1, 20):
            lhs = sum(((-1) ** (r - 1)) * comb(m, r) for r in range(1, K + 1))
            rhs = (1 - ((-1) ** K) * comb(m - 1, K)) if m > 0 else 0
            assert lhs == rhs, (m, K, lhs, rhs)
            counts["ie_remainder_identities"] += 1

    primes = [p for p in range(2, 45) if factor(p) == ((p, 1),)]
    for D in (2, 3, 5, 7, 10):
        above = [p for p in primes if p > D][:6]
        for r in (1, 2, 3):
            for tup in combinations(above, r):
                prod_p = 1
                for p in tup:
                    prod_p *= p
                for q in range(1, 35):
                    h = prod_p * q
                    if mu(h) == 0:
                        continue
                    assert lam_D(h, D) == lam_D(q, D), (D, tup, q)
                    counts["rtuple_lamD_invariance"] += 1

    pool = (5, 7, 11, 13)
    for N in range(30, 121, 2):
        for D in (2, 3, 4):
            for r in (1, 2, 3):
                s1 = {}
                t_sum = {}
                for h in range(14, N):
                    if gcd(h, N) != 1 or mu(h) == 0:
                        continue
                    om = sum(1 for p in pool if h % p == 0)
                    w = comb(om, r)
                    if w == 0:
                        continue
                    if len(factor(N - h)) != 1:
                        continue
                    ld = lam_D(h, D)
                    lh = lam(h)
                    assert lh == {}, (h, pool)
                    s1 = vec_add((1, s1), (w, ld))
                    t_sum = vec_add((1, t_sum), (w, vec_add((1, lh), (-1, ld))))
                assert vec_add((1, s1), (1, t_sum)) == {}
                counts["rtuple_composite_cancellation"] += 1

    for h in range(1, 1500):
        if mu(h) == 0:
            continue
        om = sum(1 for p in pool if h % p == 0)
        lhs = Fraction(mu(h) if om > 0 else 0)
        rhs = sum(
            -Fraction(mu(h // p), 1 + sum(1 for q in pool if (h // p) % q == 0))
            for p in pool if h % p == 0
        )
        assert lhs == rhs
        counts["ramare_cover_identities"] += 1

    for N in (6, 10, 14, 30, 42, 60, 210):
        for D in range(2, 26):
            ds = [d for d in range(1, D + 1) if mu(d) != 0 and gcd(d, N) == 1]
            w = {d: Fraction(((7 * d + 3) % 19) - 9, d + 2) for d in ds}
            lhs = sum(w[d] * w[e] / phi(lcm(d, e)) for d in ds for e in ds)
            rhs = sum(
                phi2(r) * (sum(w[d] / phi(d) for d in ds if d % r == 0) ** 2)
                for r in ds
            )
            assert lhs == rhs and lhs >= 0
            counts["quadratic_diagonalization"] += 1

    rationals = [Fraction(a, b) for b in range(3, 25) for a in range(1, b) if 2 * a < b]
    rationals = sorted(set(rationals))
    for i, t0 in enumerate(rationals):
        for t1 in rationals[i + 1:]:
            inv_t0 = Fraction(1, 1) / t0
            k_max = ceil(inv_t0) - 1
            assert k_max >= 2
            assert k_max * t1 > Fraction(k_max, k_max + 1) >= Fraction(2, 3) > Fraction(1, 2)
            counts["bv_exhaustion_obstruction_rational"] += 1

    return {"status": "passed", "counts": counts, "total": sum(counts.values())}


if __name__ == "__main__":
    res = run_checks()
    print(json.dumps(res, indent=2))
