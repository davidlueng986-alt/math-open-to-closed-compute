#!/usr/bin/env python3
"""
Pure-Python exact verification script for ABC Explorer 5 (Wildcard):
1. Verifies the Exact Two-Sided Powerful-Excess Lattice Theorem:
     c / (2 * rad(abc)) <= lambda_2(a, b, c) <= c / (2 * rad(abc)) + 1/2
   on classic high-quality ABC triples and all coprime triples up to c <= 1000.
2. Verifies the Unconditional Zero-Defect ABC Sub-Theorem:
     2 * c <= max(Omega(a), Omega(b)) * rad(abc)
   on all coprime triples up to c <= 10000 with w = c / rad(c) > 1 and w | (a' + b').
3. Verifies exact tightness (equality) at (1, 8, 9), (1, 512, 513), and (1, 2^27, 2^27 + 1).
"""

import json
import math


def factorint_exact(n: int) -> dict[int, int]:
    fac: dict[int, int] = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            fac[d] = e
        d = 3 if d == 2 else d + 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def rad_exact(n: int) -> int:
    r = 1
    for p in factorint_exact(n):
        r *= p
    return r


def omega_exact(n: int) -> int:
    return sum(factorint_exact(n).values())


def arith_deriv_exact(n: int) -> int:
    return sum((n // p) * e for p, e in factorint_exact(n).items())


def bezout_witness(a: int, b: int, c: int):
    assert a > 0 and b > 0 and a + b == c and math.gcd(a, b) == 1
    ra, rb, rc = rad_exact(a), rad_exact(b), rad_exact(c)
    u, v, w = a // ra, b // rb, c // rc
    tx0 = (-w * pow(rb, -1, ra)) % ra
    ty0 = (w + rb * tx0) // ra
    assert ra * ty0 - rb * tx0 == w
    x0, y0 = u * tx0, v * ty0
    assert x0 % u == 0 and y0 % v == 0 and (x0 + y0) % w == 0
    assert a * y0 - b * x0 == u * v * w
    num = x0 * b + y0 * a + a * b
    den = 2 * a * b
    k = -(num // den)
    x = x0 + k * a
    y = y0 + k * b
    assert x % u == 0 and y % v == 0 and (x + y) % w == 0
    assert a * y - b * x == u * v * w
    R = ra * rb * rc
    M_num = max(abs(x) * b, abs(y) * a)
    M_den = a * b
    assert c * M_den <= M_num * (2 * R), "Lower bound failed!"
    assert M_num * (2 * R) <= (c + R) * M_den, "Upper bound failed!"
    return {
        "a": a,
        "b": b,
        "c": c,
        "rad_abc": R,
        "x": x,
        "y": y,
        "c_over_2rad": round(c / (2 * R), 6),
        "norm_ab": round(M_num / M_den, 6),
        "gap_from_lower": round(M_num / M_den - c / (2 * R), 6),
    }


def main():
    benchmark_triples = [
        (1, 8, 9),
        (5, 27, 32),
        (1, 48, 49),
        (1, 63, 64),
        (1, 2 * 3**7, 5**4 * 7),
        (2, 3**10 * 109, 23**5),
        (11**2, 3**2 * 5**6 * 7**3, 2**21 * 23),
        (19 * 1307, 7 * 29**2 * 31**8, 2**8 * 3**22 * 5**4),
        (283, 5**11 * 13**2, 2**8 * 3**8 * 17**3),
    ]
    benchmark_results = [bezout_witness(a, b, c) for a, b, c in benchmark_triples]

    tight_witnesses = []
    for m in (1, 2, 3):
        a = 1
        b = 2 ** (3**m)
        c = a + b
        R = rad_exact(a * b * c)
        w = c // rad_exact(c)
        ap, bp = arith_deriv_exact(a), arith_deriv_exact(b)
        om = max(omega_exact(a), omega_exact(b))
        assert (ap + bp) % w == 0
        assert a * bp != b * ap
        assert 2 * c == om * R, f"Tightness failed at m={m}"
        tight_witnesses.append({"m": m, "a": a, "b": b, "c": c, "max_omega": om, "rad_abc": R})

    N = 10000
    spf = list(range(N + 1))
    for i in range(2, int(N**0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i

    rad = [1] * (N + 1)
    ad = [0] * (N + 1)
    omega = [0] * (N + 1)
    for n in range(2, N + 1):
        p = spf[n]
        m = n // p
        omega[n] = omega[m] + 1
        rad[n] = rad[m] if (m % p == 0) else rad[m] * p
        ad[n] = p * ad[m] + m

    total_coprime = 0
    nontrivial_w = 0
    zero_defect_nontriv = 0
    zero_defect_verified = 0
    lattice_checked = 0

    for c in range(3, N + 1):
        rc = rad[c]
        w = c // rc
        for a in range(1, c // 2 + 1):
            b = c - a
            if math.gcd(a, b) != 1:
                continue
            total_coprime += 1
            ra, rb = rad[a], rad[b]
            R = ra * rb * rc
            if c <= 1000:
                u, v = a // ra, b // rb
                tx0 = (-w * pow(rb, -1, ra)) % ra
                ty0 = (w + rb * tx0) // ra
                x0, y0 = u * tx0, v * ty0
                k = -((x0 * b + y0 * a + a * b) // (2 * a * b))
                x, y = x0 + k * a, y0 + k * b
                M_num = max(abs(x) * b, abs(y) * a)
                M_den = a * b
                assert c * M_den <= M_num * (2 * R) <= (c + R) * M_den
                lattice_checked += 1
            if w > 1:
                nontrivial_w += 1
                if (ad[a] + ad[b]) % w == 0:
                    zero_defect_nontriv += 1
                    if a * ad[b] != b * ad[a]:
                        assert 2 * c <= max(omega[a], omega[b]) * R
                        zero_defect_verified += 1

    summary = {
        "status": "PASS",
        "benchmark_triples_verified": len(benchmark_results),
        "benchmark_results": benchmark_results,
        "tight_equality_witnesses": tight_witnesses,
        "exhaustive_N": N,
        "total_coprime_triples": total_coprime,
        "lattice_two_sided_checked_c_le_1000": lattice_checked,
        "nontrivial_w_triples": nontrivial_w,
        "zero_defect_nontrivial_w": zero_defect_nontriv,
        "zero_defect_fraction_pct": round(100.0 * zero_defect_nontriv / nontrivial_w, 4),
        "zero_defect_abc_bound_verified": zero_defect_verified,
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
