#!/usr/bin/env python3
"""Exact zero-float verifier for non-orbit ABC obstructions (ABC Explorer 4).

Standard library only. All arithmetic checks use exact Python integers and
fractions.Fraction (zero floating-point comparisons).

Verifies:
1. Exact 3-modulus fixed-lattice cofactor identity and radical inequality across
   Gauss-reduced vectors of Lambda(M1, M2, M3) for powerful coprime moduli.
2. Exact rational Rankin-Euler obstruction bounds for S-smooth pigeonhole
   constructions: Psi(Y, S) <= C(eta) * R(S) * Y^eta, checked directly against
   exact smooth-number counts Psi(Y, S).
3. Exact cyclotomic LTE vs. Wieferich excess decomposition for (1, x^n - 1, x^n).
4. Exact Pell excess decomposition for (1, D*y_n^2, x_n^2).
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from math import gcd, isqrt, prod
import os
from pathlib import Path
import platform


def factor_int(n: int) -> dict[int, int]:
    assert n >= 1
    out: dict[int, int] = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            out[d] = e
        d = 3 if d == 2 else d + 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def rad_from_fac(fac: dict[int, int]) -> int:
    return prod(fac.keys()) if fac else 1


def gauss_reduce_2d(v1: tuple[int, int], v2: tuple[int, int]):
    def norm2(v: tuple[int, int]) -> int:
        return v[0] * v[0] + v[1] * v[1]

    def dot(u: tuple[int, int], v: tuple[int, int]) -> int:
        return u[0] * v[0] + u[1] * v[1]

    a, b = v1, v2
    if norm2(b) < norm2(a):
        a, b = b, a
    while True:
        na = norm2(a)
        if na == 0:
            break
        d = dot(a, b)
        q = (2 * d + na) // (2 * na) if d >= 0 else -((-2 * d + na) // (2 * na))
        b = (b[0] - q * a[0], b[1] - q * a[1])
        if norm2(b) >= na:
            break
        a, b = b, a
    return a, b


def lattice_basis_3mod(m1: int, m2: int, m3: int):
    assert gcd(m1, m2) == 1 and gcd(m1, m3) == 1 and gcd(m2, m3) == 1
    inv_m2 = pow(m2, -1, m3)
    r = (-m1 * inv_m2) % m3
    v1 = (m1, m2 * r)
    v2 = (0, m2 * m3)
    det = abs(v1[0] * v2[1] - v1[1] * v2[0])
    assert det == m1 * m2 * m3
    return v1, v2


def verify_fixed_lattices() -> tuple[dict, list]:
    counts: Counter[str] = Counter()
    high_quality_witnesses = []
    bases = [(2, 3, 5), (2, 3, 7), (2, 5, 7), (3, 5, 7), (2, 3, 11), (2, 5, 11)]
    seen_triples = set()
    for p1, p2, p3 in bases:
        for e1 in range(2, 12):
            m1 = p1 ** e1
            if m1 > 200_000:
                continue
            for e2 in range(2, 9):
                m2 = p2 ** e2
                if m2 > 200_000:
                    continue
                for e3 in range(2, 7):
                    m3 = p3 ** e3
                    if m3 > 200_000:
                        continue
                    v1, v2 = lattice_basis_3mod(m1, m2, m3)
                    r1, r2 = gauss_reduce_2d(v1, v2)
                    counts["lattices_reduced"] += 1
                    for x, y in (r1, r2):
                        if x == 0 or y == 0 or x + y == 0:
                            continue
                        g = gcd(abs(x), abs(y))
                        x0, y0 = x // g, y // g
                        z0 = x0 + y0
                        a, b, c = sorted([abs(x0), abs(y0), abs(z0)])
                        assert a + b == c and gcd(a, b) == 1
                        m1_eff = gcd(abs(x0), m1)
                        m2_eff = gcd(abs(y0), m2)
                        m3_eff = gcd(abs(z0), m3)
                        M_eff = m1_eff * m2_eff * m3_eff
                        assert (a * b * c) % M_eff == 0
                        W = (a * b * c) // M_eff
                        assert c * a * b == M_eff * W
                        counts["reduced_vectors_checked"] += 1
                        if a * b >= M_eff:
                            assert W >= c
                            counts["minkowski_generic_vectors"] += 1
                        else:
                            counts["hyperbolic_anomaly_vectors"] += 1
                        fac_a = factor_int(a)
                        fac_b = factor_int(b)
                        fac_c = factor_int(c)
                        R = rad_from_fac(fac_a) * rad_from_fac(fac_b) * rad_from_fac(fac_c)
                        fac_W = factor_int(W)
                        R_W = rad_from_fac(fac_W)
                        assert R % R_W == 0
                        assert c * a * b * R_W <= M_eff * W * R
                        if c ** 5 > R ** 7 and (a, b, c) not in seen_triples:
                            seen_triples.add((a, b, c))
                            high_quality_witnesses.append({
                                "a": a, "b": b, "c": c, "rad": R,
                                "moduli": [m1, m2, m3],
                                "M_eff": M_eff, "W": W, "R_W": R_W,
                                "q_gt_1_5": bool(c ** 2 > R ** 3),
                            })
    high_quality_witnesses.sort(key=lambda w: (w["c"], w["a"]))
    return dict(sorted(counts.items())), high_quality_witnesses


def generate_smooth_count(primes: list[int], Y: int) -> int:
    nums = [1]
    for p in primes:
        new_nums = []
        for x in nums:
            v = x
            while v <= Y:
                new_nums.append(v)
                v *= p
        nums = new_nums
    return len(nums)


def verify_rankin_euler() -> dict:
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    results = []
    checks = 0
    for k in (2, 3, 4, 5, 6, 8, 10, 11):
        bad_primes = []
        good_primes = []
        for p in primes:
            if (p - 1) ** k < p ** (k - 1):
                bad_primes.append(p)
            else:
                good_primes.append(p)
            checks += 1
        D = 10000
        C_rat = Fraction(1, 1)
        for p in bad_primes:
            target = p * (D ** k)
            lo, hi = D, p * D
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if mid ** k <= target:
                    lo = mid
                else:
                    hi = mid - 1
            q = lo
            assert q ** k <= target < (q + 1) ** k
            assert q > D
            C_rat *= Fraction(q, p * (q - D))
        smooth_checks = 0
        for prefix_len in range(1, 9):
            S = primes[:prefix_len]
            R_S = prod(S)
            for Y in (100, 1000, 10_000, 100_000):
                psi = generate_smooth_count(S, Y)
                lhs = Fraction(psi ** k, 1)
                rhs = (C_rat * R_S) ** k * Y
                assert lhs <= rhs, f"Failed for k={k}, S={S}, Y={Y}"
                smooth_checks += 1
                checks += 1
        results.append({
            "k": k,
            "eps": f"1/{k - 1}",
            "eta": f"1/{k}",
            "bad_primes": bad_primes,
            "first_good_prime": good_primes[0] if good_primes else None,
            "C_rat_upper_num": C_rat.numerator,
            "C_rat_upper_den": C_rat.denominator,
            "smooth_checks_passed": smooth_checks,
        })
    return {"total_checks": checks, "regimes": results}


def verify_cyclotomic_lte() -> dict:
    checked = 0
    wieferich_hits = []
    for x in (2, 3, 5, 6, 7, 10):
        for n in range(2, 32):
            c = x ** n
            if c > 10 ** 14:
                continue
            b = c - 1
            assert gcd(x, b) == 1
            fac_x = factor_int(x)
            fac_b = factor_int(b)
            R_x = rad_from_fac(fac_x)
            R_b = rad_from_fac(fac_b)
            R = R_x * R_b
            excess_b = b // R_b
            assert R_b * excess_b == b
            assert b * R_x == R * excess_b
            assert c * R_x <= 2 * R * excess_b
            lte_part = 1
            wief_part = 1
            for p, e in fac_b.items():
                vn = 0
                t = n
                while t % p == 0:
                    vn += 1
                    t //= p
                lte_e = min(e - 1, vn)
                wief_e = (e - 1) - lte_e
                lte_part *= p ** lte_e
                wief_part *= p ** wief_e
            assert lte_part * wief_part == excess_b
            assert n % lte_part == 0
            assert lte_part <= n
            if wief_part > 1 and c ** 5 > R ** 6:
                wieferich_hits.append({
                    "x": x, "n": n, "c": c, "rad": R,
                    "lte_part": lte_part, "wief_part": wief_part,
                })
            checked += 1
    return {"checked": checked, "high_q_wieferich_hits": wieferich_hits}


def verify_pell() -> dict:
    checked = 0
    high_q = []
    for D in (2, 3, 5, 6, 7, 10, 11, 13, 14, 15):
        y = 1
        while True:
            x2 = 1 + D * y * y
            x = isqrt(x2)
            if x * x == x2:
                break
            y += 1
        x1, y1 = x, y
        xn, yn = x1, y1
        for n in range(1, 15):
            c = xn * xn
            if c > 10 ** 14:
                break
            b = D * yn * yn
            assert 1 + b == c and gcd(xn, D * yn) == 1
            fac_x = factor_int(xn)
            fac_Dy = factor_int(D * yn)
            R_x = rad_from_fac(fac_x)
            R_Dy = rad_from_fac(fac_Dy)
            R = R_x * R_Dy
            E_x = xn // R_x
            E_Dy = (D * yn) // R_Dy
            assert R_x * E_x == xn and R_Dy * E_Dy == D * yn
            assert c * D * yn == xn * R * E_x * E_Dy
            assert D * c * c <= 2 * (R * E_x * E_Dy) ** 2
            if c ** 5 > R ** 6:
                high_q.append({
                    "D": D, "n": n, "x": xn, "y": yn, "c": c,
                    "rad": R, "E_x": E_x, "E_Dy": E_Dy,
                })
            checked += 1
            xn, yn = xn * x1 + D * yn * y1, xn * y1 + yn * x1
    return {"checked": checked, "high_q_pell_hits": high_q}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)

    lat_counts, lat_witnesses = verify_fixed_lattices()
    rankin_res = verify_rankin_euler()
    cyclo_res = verify_cyclotomic_lte()
    pell_res = verify_pell()

    certs = {
        "fixed_lattice_high_q_witnesses": lat_witnesses,
        "rankin_euler_regimes": rankin_res["regimes"],
        "cyclotomic_high_q_hits": cyclo_res["high_q_wieferich_hits"],
        "pell_high_q_hits": pell_res["high_q_pell_hits"],
    }
    cert_bytes = json.dumps(certs, sort_keys=True, separators=(",", ":")).encode()
    (args.out / "certificates.json").write_bytes(cert_bytes + b"\n")

    result = {
        "status": "CHECKED",
        "scope": "Exact zero-float verification of non-orbit ABC obstructions (fixed-lattice, S-smooth Rankin-Euler, cyclotomic LTE, Pell).",
        "python": platform.python_version(),
        "counts": {
            "fixed_lattice": lat_counts,
            "rankin_euler_total_checks": rankin_res["total_checks"],
            "cyclotomic_checked": cyclo_res["checked"],
            "pell_checked": pell_res["checked"],
        },
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "certificate_sha256": hashlib.sha256(cert_bytes).hexdigest(),
        "github": {
            k: os.environ.get(k)
            for k in ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")
        },
        "abc_conjecture_status": "OPEN",
        "all_checks_passed": True,
    }
    (args.out / "result.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
