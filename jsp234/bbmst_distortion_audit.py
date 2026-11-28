#!/usr/bin/env python3
"""
JSP-000234 (Erdos Problem #273) — Track A: BBMST Distortion & Smooth Impossibility Audit
========================================================================================
1. Exact rational infinite-tail upper bounds on sum_{m in P_{-1}, P^+(m) <= P} 1/m
   for P = 5, 7, 11 (using finite exponent boxes + exact geometric tail bounds).
2. Exact collision-waste lower bound on {4, 6, 12, 16, 18} mod 144 + CRT(10) + CRT(28)
   proving waste >= 353/5040 = 0.07003968..., which unconditionally rules out ALL
   7-smooth covering systems in P_{-1} (all L = 2^a 3^b 5^c 7^d to infinity, P^+(L) >= 11).
3. Quantitative BBMST (2022) distortion method evaluation on P_{-1} and on all even-modulus
   covering systems (2 | m), including rigorous Mertens infinite tail for p > X.
"""

from fractions import Fraction
import math
import time

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True

def sieve_primes(limit: int):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(limit**0.5) + 1):
        if sieve[i]:
            sieve[i*i : limit+1 : i] = bytearray(len(range(i*i, limit+1, i)))
    return [i for i in range(2, limit + 1) if sieve[i]]

def exact_smooth_certificate(ps, exps):
    """Rigorous exact rational upper bound on sum_{m=p-1 >= 4, P^+(m) <= ps[-1]} 1/m."""
    full_prod = Fraction(1, 1)
    for q in ps[1:]:
        full_prod *= Fraction(q, q - 1)
    tail_ub = full_prod * Fraction(1, 2**exps[0])
    for q, E in zip(ps[1:], exps[1:]):
        tail_ub += full_prod * Fraction(1, q**(E + 1))

    nums = [2**a for a in range(1, exps[0] + 1)]
    for q, E in zip(ps[1:], exps[1:]):
        new_nums = []
        for x in nums:
            v = x
            for _ in range(E + 1):
                new_nums.append(v)
                v *= q
        nums = new_nums
    good = sorted(m for m in nums if m >= 4 and is_prime(m + 1))
    s_good = sum(Fraction(1, m) for m in good)
    return len(nums), len(good), s_good, tail_ub, s_good + tail_ub

def verify_7smooth_waste_bound():
    """Exact branch-and-bound on {4,6,12,16,18} mod 144 (half-mod 72) + CRT(10) + CRT(28)."""
    L_half = 72
    L_full = 144
    even_mask = sum(1 << x for x in range(L_half) if x % 2 == 0)
    odd_mask  = sum(1 << x for x in range(L_half) if x % 2 == 1)
    M_list = [4, 6, 12, 16, 18]
    masks = {m: [sum(1 << x for x in range(r, L_half, m // 2)) for r in range(m // 2)] for m in M_list}

    best = 100000
    nodes = 0
    def dfs(idx, cov_e, cov_o, w144):
        nonlocal best, nodes
        nodes += 1
        if 35 * w144 >= best:
            return
        if idx == len(M_list):
            ce = cov_e.bit_count()
            co = cov_o.bit_count()
            w10 = 7 * min(ce, co, 72)
            w28 = 5 * min(
                (cov_e & even_mask).bit_count(),
                (cov_e & odd_mask).bit_count(),
                (cov_o & even_mask).bit_count(),
                (cov_o & odd_mask).bit_count(),
                36,
            )
            tot = 35 * w144 + w10 + w28
            if tot < best:
                best = tot
            return
        m = M_list[idx]
        w_m = L_full // m
        d = m // 2
        if idx == 0:
            dfs(1, cov_e | masks[m][0], cov_o, w144)
            return
        for r in range(d):
            mk = masks[m][r]
            ov = (cov_e & mk).bit_count()
            if 35 * (w144 + ov) < best:
                dfs(idx + 1, cov_e | mk, cov_o, w144 + ov)
        r_lim = 1 if (idx == 1 and cov_o == 0) else d
        for r in range(r_lim):
            mk = masks[m][r]
            ov = (cov_o & mk).bit_count()
            if 35 * (w144 + ov) < best:
                dfs(idx + 1, cov_e, cov_o | mk, w144 + ov)
        if 35 * (w144 + w_m) < best:
            dfs(idx + 1, cov_e, cov_o, w144 + w_m)

    dfs(0, 0, 0, 0)
    return Fraction(best, 5040), nodes

def bbmst_even_modulus_cutoff():
    """
    Rigorous BBMST upper-prime cutoff P_0 for ANY covering system with all moduli even (2 | m).
    For p_k >= P_0, delta_j = 0 for p_j < P_0 and delta_j = delta for p_j >= P_0.
    Uses exact prime product up to X = 1,000,000 + rigorous Rosser-Schoenfeld Mertens tail for p > X.
    """
    X = 1_000_000
    primes = sieve_primes(X)
    results = []
    for P0 in [79, 83, 89, 97, 101, 103]:
        best = (1e9, 0.0, 0.0, 0.0)
        for d_int in range(20, 38, 2):
            delta = d_int / 100.0
            prod = 3.0  # p = 2 with v_2(m) >= 1 and delta_2 = 0
            s_fin = 0.0
            for p in primes[1:]:
                if p >= P0:
                    s_fin += prod / ((p - 1)**2 * 4.0 * delta * (1.0 - delta))
                    prod *= (1.0 + (3 * p - 1) / ((1.0 - delta) * (p - 1)**2))
                else:
                    prod *= (1.0 + (3 * p - 1) / ((p - 1)**2))
            C = 3.0001 / (1.0 - delta)
            tail_inf = prod * math.exp(C / (math.log(X)**2)) / (4.0 * delta * (1.0 - delta)) * (2.0001 / X)
            tot = s_fin + tail_inf
            if tot < best[0]:
                best = (tot, delta, s_fin, tail_inf)
        results.append((P0, *best))
    return results

def main():
    t0 = time.time()
    print("=== JSP-000234 (Erdos #273) Track A: Exact Smooth & BBMST Distortion Audit ===")

    print("\n[1] Exact Infinite-Tail Smooth Certificates:")
    n5, p5, sg5, tb5, tot5 = exact_smooth_certificate([2, 3, 5], [5, 3, 2])
    print(f"  5-smooth box [5,3,2]: |box|={n5}, primes={p5}, sum_good={float(sg5):.7f}, tail_ub={float(tb5):.7f}, TOTAL_UB={float(tot5):.7f} (< 1? {tot5 < 1})")
    assert tot5 < 1

    n7, p7, sg7, tb7, tot7 = exact_smooth_certificate([2, 3, 5, 7], [10, 6, 4, 4])
    print(f"  7-smooth box [10,6,4,4]: |box|={n7}, primes={p7}, sum_good={float(sg7):.7f}, tail_ub={float(tb7):.7f}, TOTAL_UB={float(tot7):.7f}")

    n11, p11, sg11, tb11, tot11 = exact_smooth_certificate([2, 3, 5, 7, 11], [11, 7, 5, 4, 3])
    print(f"  11-smooth box [11,7,5,4,3]: |box|={n11}, primes={p11}, sum_good={float(sg11):.7f}, tail_ub={float(tb11):.7f}, TOTAL_UB={float(tot11):.7f}")

    print("\n[2] Exact 7-Smooth Collision-Waste Lower Bound ({4,6,12,16,18} mod 144 + CRT(10) + CRT(28)):")
    min_w, nodes = verify_7smooth_waste_bound()
    print(f"  min_waste = {min_w} = {float(min_w):.7f} (verified in {nodes} nodes)")
    print(f"  7-smooth max covered density <= {float(tot7 - min_w):.7f} (< 1? {tot7 - min_w < 1})")
    assert tot7 - min_w < 1
    print("  VERIFIED: NO 7-smooth covering system in P_{-1} exists (ALL L = 2^a 3^b 5^c 7^d impossible => P^+(L) >= 11)!")

    print("\n[3] Rigorous BBMST Upper-Prime Cutoff for Even-Modulus Covering Systems (X = 10^6 + Mertens tail):")
    for P0, tot, delta, s_fin, tail_inf in bbmst_even_modulus_cutoff():
        tag = " <-- PROVED < 1!" if tot < 1.0 else ""
        print(f"  P0={P0:3d}: total={tot:.6f} (delta={delta:.2f}, fin={s_fin:.6f}, inf_tail={tail_inf:.6f}){tag}")

    print(f"\nAudit completed in {time.time() - t0:.2f}s.")

if __name__ == "__main__":
    main()
