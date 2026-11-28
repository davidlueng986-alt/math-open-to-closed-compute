#!/usr/bin/env python3
"""
Master Exact Verification Suite for JACOBIAN-C2 Wave 5 Explorer 2.
"""
from fractions import Fraction
import sympy as sp


def exact_min_loss(p: int, e: int, two_m: int, L: int, i: int, kappa: int = 5) -> int:
    N = p**e
    m = two_m // 2
    pi = p**i
    best = None
    if pi >= L + 1:
        r = max(1, (kappa * (L + 1) + pi - 1) // pi)
        r_limit = N // pi
        while r <= r_limit:
            n = r * pi
            k_max = min(m, n // (L + 1))
            if k_max >= kappa:
                loss = n - L * k_max - 1
                if best is None or loss < best:
                    best = loss
                if k_max == m:
                    break
                if best is not None and (r + 1) * pi >= (best + 1) * (L + 1):
                    break
            r += 1
    else:
        k = kappa
        while k <= m:
            if best is not None and k - 1 >= best:
                break
            n = pi * (((L + 1) * k + pi - 1) // pi)
            if n > N:
                break
            loss = n - L * k - 1
            if best is None or loss < best:
                best = loss
            k += 1
    return best


def divs_of_pe_minus_1(p: int, e: int):
    f1 = sp.factorint(p - 1)
    f2 = sp.factorint((p**e - 1) // (p - 1))
    for k, v in f2.items():
        f1[k] = f1.get(k, 0) + v
    ds = [1]
    for pr, ex in f1.items():
        ds = [d * pr**a for d in ds for a in range(ex + 1)]
    return ds


def main():
    # 1. N = p^5, j_T = 3 (7 <= p < 127)
    checked_p5 = 0
    for p in sp.primerange(7, 127):
        if p % 4 != 3: continue
        nm1 = p**5 - 1
        for two_m in divs_of_pe_minus_1(p, 5):
            L = nm1 // two_m
            if two_m < 10 or two_m % 2 != 0 or L < 3 or L % 2 != 1: continue
            checked_p5 += 1
            A = (two_m // 2) * L
            u = sp.multiplicity(p, L + 1)
            ub = Fraction(1, A) + sum(Fraction(1, exact_min_loss(p, 5, two_m, L, i)) for i in range(u + 1, 5))
            assert ub < Fraction(1, 2)
    print(f"[PASS] N=p^5 j_T=3 (7<=p<127): {checked_p5} triples checked, 0 survivors")

    # 2. N = p^9, j_T = 2 (7 <= p < 43)
    checked_p9 = 0
    for p in sp.primerange(7, 43):
        if p % 4 != 3: continue
        nm1 = p**9 - 1
        for two_m in divs_of_pe_minus_1(p, 9):
            L = nm1 // two_m
            if two_m < 10 or two_m % 2 != 0 or L < 3 or L % 2 != 1: continue
            checked_p9 += 1
            A = (two_m // 2) * L
            u = sp.multiplicity(p, L + 1)
            ub = Fraction(1, A) + sum(Fraction(1, exact_min_loss(p, 9, two_m, L, i)) for i in range(u + 1, 9))
            assert ub < Fraction(1, 1)
    print(f"[PASS] N=p^9 j_T=2 (7<=p<43):  {checked_p9} triples checked, 0 survivors")

    # 3. N = p^3, j_T = 4 (7 <= p < 443)
    surv_eq, surv_opp = [], []
    for p in sp.primerange(7, 443):
        if p % 4 != 3: continue
        nm1 = p**3 - 1
        for two_m in divs_of_pe_minus_1(p, 3):
            L = nm1 // two_m
            if two_m < 10 or two_m % 2 != 0 or L < 3 or L % 2 != 1 or (L + 1) % p == 0: continue
            A = (two_m // 2) * L
            g1 = exact_min_loss(p, 3, two_m, L, 1)
            g2 = exact_min_loss(p, 3, two_m, L, 2)
            ub = Fraction(1, A) + Fraction(1, g1) + Fraction(1, g2)
            if ub >= Fraction(1, 3):
                surv_eq.append((p, two_m, L, g1, g2, ub))
            if ub >= Fraction(1, 4):
                surv_opp.append((p, two_m, L, g1, g2, ub))
    assert len(surv_eq) == 1 and surv_eq[0][:3] == (11, 70, 19)
    assert len(surv_opp) == 3 and [x[:3] for x in surv_opp] == [(7, 114, 3), (11, 14, 95), (11, 70, 19)]
    print(f"[PASS] N=p^3 j_T=4 equal: 1 survivor {surv_eq[0][:5]}; opposite: 3 survivors (all p<=11)")
    print("ALL_PYTHON_CHECKS_PASSED")


if __name__ == "__main__":
    main()
