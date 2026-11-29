#!/usr/bin/env python3
"""
ABC Wave 13 — Exact Zero-Float Verification Suite.
Verifies all four Wave 13 pillars using 100% exact arithmetic (int, Fraction, sympy GF(p)[t]):
  1. Control-System Sanity Test: F_p[t] Frobenius counterexamples
     1 + t^(p^k) = (1+t)^(p^k) and 1 + t^(2*p^k) = (1+t^2)^(p^k).
  2. Analogous-World Contrast in Z:
     - Archimedean Binomial Carry Obstruction (p | carry AND carry >= p*x*y*max(x,y)^(p-2))
     - Exact Integer Wronskian-Vanishing Rigidity (a*b' = b*a' iff self-powers with equal ratio)
     - Impossibility of a = 1 Wronskian vanishing for all b >= 2.
  3. Unconditional Quantitative Defect-ABC Bound:
     2*c <= max(Omega(a), Omega(b)) * rad(abc) * E_c  (all coprime triples with a*b' != b*a').
  4. Weighted-Leibniz Lift-Obstruction & Extremal-Anatomy Descent:
     Exact defect residuals E_a, E_b, E_c and minimum required Leibniz weight ||w||_inf
     on high-quality record ABC triples and exhaustive coprime triples up to c <= 3000.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from math import gcd
from pathlib import Path
import platform
import sympy as sp


def factor_int(n: int) -> dict[int, int]:
    assert n >= 1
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


def rad(n: int) -> int:
    r = 1
    for p in factor_int(n):
        r *= p
    return r


def exc(n: int) -> int:
    return n // rad(n)


def big_omega(n: int) -> int:
    return sum(factor_int(n).values())


def arith_deriv(n: int) -> int:
    if n <= 1:
        return 0
    return sum((n // p) * e for p, e in factor_int(n).items())


def is_self_power(n: int) -> bool:
    return all(e % p == 0 for p, e in factor_int(n).items())


def verify_fp_frobenius_control() -> dict:
    t = sp.Symbol("t")
    f1 = []
    for p in (2, 3, 5, 7, 11):
        dom = sp.GF(p)
        for k in (1, 2):
            pk = p ** k
            A = sp.Poly(1, t, domain=dom)
            B = sp.Poly(t ** pk, t, domain=dom)
            C = sp.Poly((1 + t) ** pk, t, domain=dom)
            assert A + B == C
            assert sp.gcd(A, B) == sp.Poly(1, t, domain=dom)
            assert sp.gcd(B, C) == sp.Poly(1, t, domain=dom)
            dA, dB, dC = A.diff(), B.diff(), C.diff()
            assert dA.is_zero and dB.is_zero and dC.is_zero
            assert (A * dB - B * dA).is_zero
            assert (dC - dA - dB).is_zero
            rad_poly = sp.Poly(t * (1 + t), t, domain=dom)
            assert rad_poly.degree() == 2
            f1.append({
                "p": p, "k": k, "deg_C": int(C.degree()), "deg_rad": 2,
                "quality_exact": str(Fraction(int(C.degree()), 2)),
            })

    f2 = []
    for p in (3, 5, 7, 11):
        dom = sp.GF(p)
        for k in (1, 2):
            pk = p ** k
            A = sp.Poly(1, t, domain=dom)
            B = sp.Poly(t ** (2 * pk), t, domain=dom)
            C = sp.Poly((1 + t ** 2) ** pk, t, domain=dom)
            assert A + B == C
            assert sp.gcd(A, B) == sp.Poly(1, t, domain=dom)
            assert sp.gcd(B, C) == sp.Poly(1, t, domain=dom)
            dA, dB, dC = A.diff(), B.diff(), C.diff()
            assert dA.is_zero and dB.is_zero and dC.is_zero
            assert (A * dB - B * dA).is_zero
            assert (dC - dA - dB).is_zero
            rad_poly = sp.Poly(t * (1 + t ** 2), t, domain=dom)
            assert rad_poly.degree() == 3
            f2.append({
                "p": p, "k": k, "deg_C": int(C.degree()), "deg_rad": 3,
                "quality_exact": str(Fraction(int(C.degree()), 3)),
            })
    return {
        "family_1_cases_verified": len(f1),
        "family_2_cases_verified": len(f2),
        "max_quality_family_1": f1[-1]["quality_exact"],
        "max_quality_family_2": f2[-1]["quality_exact"],
        "family_1_samples": f1[:6],
        "family_2_samples": f2[:6],
    }


def verify_archimedean_carry() -> dict:
    primes = (2, 3, 5, 7, 11, 13)
    checked = 0
    equality_cases = 0
    for p in primes:
        for x in range(1, 21):
            for y in range(1, 21):
                carry = (x + y) ** p - (x ** p + y ** p)
                lb = p * x * y * (max(x, y) ** (p - 2))
                assert carry % p == 0
                assert carry >= lb > 0
                if carry == lb:
                    equality_cases += 1
                checked += 1
    return {
        "primes_tested": list(primes),
        "grid_pairs_per_prime": 400,
        "total_checks": checked,
        "exact_equality_cases_at_p_eq_2": equality_cases,
    }


def verify_exhaustive_triples(limit_c: int = 3000) -> dict:
    spf = list(range(limit_c + 1))
    for i in range(2, int(limit_c ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit_c + 1, i):
                if spf[j] == j:
                    spf[j] = i

    rad_arr = [1] * (limit_c + 1)
    ad_arr = [0] * (limit_c + 1)
    om_arr = [0] * (limit_c + 1)
    sp_arr = [True] * (limit_c + 1)
    for n in range(2, limit_c + 1):
        p = spf[n]
        m = n // p
        om_arr[n] = om_arr[m] + 1
        rad_arr[n] = rad_arr[m] if (m % p == 0) else rad_arr[m] * p
        ad_arr[n] = p * ad_arr[m] + m
        tmp = n
        ok = True
        while tmp > 1:
            q = spf[tmp]
            e = 0
            while tmp % q == 0:
                tmp //= q
                e += 1
            if e % q != 0:
                ok = False
                break
        sp_arr[n] = ok

    total_coprime = 0
    a_eq_1_count = 0
    wronskian_zero_list = []
    defect_bound_checked = 0
    nontrivial_ec_count = 0
    zero_defect_nontrivial_ec = 0
    full_defect_nontrivial_ec = 0

    for c in range(3, limit_c + 1):
        rc = rad_arr[c]
        ec = c // rc
        cp = ad_arr[c]
        for a in range(1, c // 2 + 1):
            b = c - a
            if gcd(a, b) != 1:
                continue
            total_coprime += 1
            ra, rb = rad_arr[a], rad_arr[b]
            ea, eb = a // ra, b // rb
            ap, bp = ad_arr[a], ad_arr[b]
            R = ra * rb * rc

            w_zero = (a * bp == b * ap)
            if sp_arr[a] and sp_arr[b]:
                assert ap % a == 0 and bp % b == 0
                char_exact = (ap // a == bp // b)
            else:
                char_exact = False
            assert w_zero == char_exact, f"Rigidity mismatch at ({a}, {b}, {c})"

            if a == 1:
                a_eq_1_count += 1
                assert not w_zero

            if w_zero:
                wronskian_zero_list.append({
                    "a": a, "b": b, "c": c,
                    "ratio": ap // a, "rad_abc": R, "c_le_rad": (c <= R),
                })
            else:
                g_c = gcd(ec, ap + bp)
                assert g_c == gcd(ec, cp - ap - bp)
                E_c = ec // g_c
                W_ab = a * bp - b * ap
                assert W_ab % (ea * eb * g_c) == 0
                assert 2 * c <= max(om_arr[a], om_arr[b]) * R * E_c
                defect_bound_checked += 1
                if ec > 1:
                    nontrivial_ec_count += 1
                    if E_c == 1:
                        zero_defect_nontrivial_ec += 1
                    if g_c == 1:
                        full_defect_nontrivial_ec += 1

    return {
        "limit_c": limit_c,
        "exhaustive_completion": True,
        "total_coprime_triples_checked": total_coprime,
        "a_eq_1_triples_checked_nonzero_wronskian": a_eq_1_count,
        "wronskian_vanishing_count": len(wronskian_zero_list),
        "wronskian_vanishing_triples": wronskian_zero_list,
        "unconditional_defect_bound_verified": defect_bound_checked,
        "nontrivial_exc_c_triples": nontrivial_ec_count,
        "zero_defect_nontrivial_exc_c": zero_defect_nontrivial_ec,
        "zero_defect_exact_fraction": str(Fraction(zero_defect_nontrivial_ec, nontrivial_ec_count)),
        "full_defect_gcd1_nontrivial_exc_c": full_defect_nontrivial_ec,
        "full_defect_gcd1_exact_fraction": str(Fraction(full_defect_nontrivial_ec, nontrivial_ec_count)),
    }


def verify_extremal_records() -> list[dict]:
    records = [
        ("Reyssat_1987", 2, 3**10 * 109, 23**5),
        ("de_Weger_1", 1, 2 * 3**7, 5**4 * 7),
        ("Nitaj_1993", 11**2, 3**2 * 5**6 * 7**3, 2**21 * 23),
        ("Nitaj_1996", 19 * 1307, 7 * 29**2 * 31**8, 2**8 * 3**22 * 5**4),
        ("Browkin_1994", 283, 5**11 * 13**2, 2**8 * 3**8 * 17**3),
        ("Ralf_Bonse", 1, 2**4 * 3**7 * 547, 5**8 * 7**2),
        ("Masser_81", 1, 80, 81),
        ("Small_32", 5, 27, 32),
        ("Tight_1_8_9", 1, 8, 9),
        ("Tight_1_512_513", 1, 512, 513),
    ]
    rows = []
    for name, a, b, c in records:
        assert a + b == c and gcd(a, b) == 1
        if a > b:
            a, b = b, a
        R = rad(a * b * c)
        ea, eb, ec = exc(a), exc(b), exc(c)
        ap, bp, cp = arith_deriv(a), arith_deriv(b), arith_deriv(c)
        W_ab = a * bp - b * ap
        W_ac = a * cp - c * ap
        assert W_ab != 0
        Delta = cp - ap - bp
        g_c = gcd(ec, ap + bp)
        assert g_c == gcd(ec, Delta)
        E_c = ec // g_c
        g_b = gcd(eb, cp - ap)
        assert g_b == gcd(eb, Delta)
        E_b = eb // g_b
        om_ab = max(big_omega(a), big_omega(b))
        om_ac = max(big_omega(a), big_omega(c))
        assert W_ab % (ea * eb * g_c) == 0
        assert 2 * c <= om_ab * R * E_c
        if W_ac != 0:
            assert 2 * b <= om_ac * R * E_b
        min_w_ceil = (2 * c + om_ab * R - 1) // (om_ab * R)
        rows.append({
            "name": name,
            "a": a, "b": b, "c": c,
            "rad_abc": R,
            "q_gt_1": (c > R),
            "q_gt_3_2": (c ** 2 > R ** 3),
            "exc_b": eb, "exc_c": ec,
            "gcd_ec_Delta": g_c, "E_c": E_c,
            "gcd_eb_Delta": g_b, "E_b": E_b,
            "max_omega_ab": om_ab,
            "min_zero_defect_weight_ceil": min_w_ceil,
        })
    return rows


def main():
    result = {
        "status": "CHECKED",
        "wave": "W13-20261129",
        "abc_conjecture_status": "OPEN",
        "zero_float_arithmetic": True,
        "python_version": platform.python_version(),
        "sympy_version": sp.__version__,
        "fp_frobenius_control_system": verify_fp_frobenius_control(),
        "archimedean_binomial_carry": verify_archimedean_carry(),
        "exhaustive_integer_triples": verify_exhaustive_triples(3000),
        "extremal_record_triples": verify_extremal_records(),
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
